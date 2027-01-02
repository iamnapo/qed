import { guess, type Guess, type Read, type Row, type Table, type Variable } from "./guess.ts";
import {
	bigBinary,
	bigCompare,
	bigConstant,
	boolean,
	LIMIT,
	whole,
	type BigIntValue,
	type BooleanValue,
	type Cell,
	type Context,
	type Env,
	type Kind,
	type Numbers,
	type NumberValue,
	type Value,
} from "./model.ts";
import { Unknown, type Program, type Reading } from "./reader.ts";
import { keyOf, type Replay } from "./replay.ts";
import { bindingsIn, declaredIn, isFunction, type FunctionNode } from "./syntax.ts";
import { and, implies, ite, not, or } from "./terms.ts";
import { DEEPEST, type ReplayReport } from "./trace.ts";

import type {
	CallExpression,
	DoWhileStatement,
	Expression,
	ForStatement,
	Identifier,
	Node,
	Pattern,
	Statement,
	SwitchStatement,
	TryStatement,
	WhileStatement,
} from "acorn";

import type { Solver } from "./z3.ts";

export type Claim = {
	kind: Kind;
	facts: string[];
	goal: string;
	why: string;
	node: Node;
	divisor: bigint | undefined;
	loose: boolean;
};
export type Options = {
	program: Program;
	reading: Reading;
	numbers: Numbers;
	solver: Solver;
	replay: Replay;
	traces: ReplayReport;
	unroll: boolean;
};

type Item = { term: string; branch: boolean };
type Flow = { next: State | undefined; returns: State[]; breaks: State[]; continues: State[] };
type Loop = DoWhileStatement | ForStatement | WhileStatement;
type FunctionValue = Extract<Value, { type: "function" }>;
type Summary = (args: Value[], state: State, node: Node) => Value;
type Frame = { node: FunctionNode; env: Env | undefined; key: string; summary: Summary | undefined };
type Round = { test: string; leave: State | undefined; inside: State; ends: State[]; flow: Flow };

const CHECKED: Cell = { key: "checked", name: "checked" };
const RESULT: Cell = { key: "result", name: "result" };
const UNDEFINED: Value = { type: "undefined" };
const MOST_UNROLLED = 64;
const MOST_FOLLOWED = 5000;
const MOST_KINDS = 16;
const MOST_ROWS = 400;
const ROWS_OF_ONE = 14;
const GUESS_STEPS = 1_000_000;
const SMALLER = "a smaller range may work: `assume` fewer than 100,000 combinations, and every one is run";

class State {
	path: Item[];
	store: Map<Cell, Value>;
	loose: boolean;

	constructor(path: Item[], store: Map<Cell, Value>, loose: boolean) {
		this.path = path;
		this.store = store;
		this.loose = loose;
	}

	get dead(): boolean {
		return this.path.at(-1)?.term === "false";
	}

	get facts(): string[] {
		return this.path.map(({ term }) => term);
	}

	fork(...guards: string[]): State {
		return new State(
			[...this.path, ...guards.filter((term) => term !== "true").map((term) => ({ term, branch: true }))],
			new Map(this.store),
			this.loose,
		);
	}

	learn(term: string): void {
		if (term !== "true" && !this.dead) this.path.push({ term, branch: false });
	}

	become({ path, store, loose }: State): void {
		this.path = path;
		this.store = store;
		this.loose = loose;
	}
}

const isNothing = ({ type }: Value): boolean => type === "null" || type === "undefined";
const asNumber = (value: BigIntValue | NumberValue): NumberValue =>
	value.type === "number" ? value : { type: "number", term: value.term };
const unsetIn = (value: Value): string | undefined =>
	value.type === "mixed"
		? value.cases.find(([, one]) => one.type === "unset")?.[0]
		: value.type === "unset"
			? "true"
			: undefined;

const nameOf = (key: Node): string => {
	const { name, value } = key as { name?: string; value?: unknown };
	return name ?? String(value);
};

const flowOf = (next: State | undefined): Flow => ({ next, returns: [], breaks: [], continues: [] });

const hasObject = (value: Value): boolean => {
	if (value.type === "mixed") return value.cases.some(([, one]) => hasObject(one));
	return value.type === "tuple" && (value.keys !== undefined || value.items.some((item) => hasObject(item)));
};

export class Executor {
	readonly #options: Options;

	readonly #numbers: Numbers;

	readonly #ids: Map<Node, number>;

	readonly #names = new Map<string, string>();

	readonly #symbols = new Map<string, Set<string>>();

	readonly #frames: Frame[] = [];

	#dry = 0;

	#thrown: State[] | undefined;

	#tries = 0;

	#count = 0;

	#followed = 0;

	readonly claims: Claim[] = [];

	readonly reaches: { node: Node; facts: string[] }[] = [];

	readonly notes = new Set<string>();

	readonly inputs: string[] = [];

	constructor(options: Options) {
		this.#options = options;
		this.#numbers = options.numbers;
		this.#ids = new Map(options.replay.nodes.map((node, index) => [node, index]));
	}

	#name(term: string, sort: string): string {
		if (!term.startsWith("(") || /^\(- \d+\)$/.test(term)) return term;
		const known = this.#names.get(term);
		if (known) return known;
		this.#count += 1;
		const name = `t${this.#count}`;
		this.#options.solver.declare(`(define-fun ${name} () ${sort} ${term})`);
		this.#names.set(term, name);
		this.#symbols.set(name, new Set(this.symbolsOf(term)));
		return name;
	}

	#follow(node: Node): void {
		this.#followed += 1;
		if (this.#followed > MOST_FOLLOWED)
			throw new Unknown("this takes too many steps to follow, whatever the inputs are", node, SMALLER);
	}

	#undo(claims: number, reaches: number): void {
		this.claims.length = claims;
		this.reaches.length = reaches;
	}

	#context(state: State, node: Node): Context {
		return {
			node,
			name: (term, sort) => this.#name(term, sort),
			fresh: (sort) => this.fresh(sort),
			need: (goal, kind, why, divisor) => {
				this.#need(state, goal, kind, why, node, divisor);
			},
			note: (limit) => {
				if (this.#dry === 0) this.notes.add(limit);
			},
		};
	}

	#need(state: State, goal: string, kind: Kind, why: string, node: Node, divisor?: bigint): void {
		if (goal === "true" || state.dead || state.path.some(({ term }) => term === goal)) return;
		if (kind === "throw" && this.#thrown) {
			this.#thrown.push(state.fork(not(goal)));
			state.path.push({ term: goal, branch: true });
			return;
		}

		const loose = state.loose || this.#tries > 0;
		if (this.#dry === 0) this.claims.push({ kind, facts: state.facts, goal, why, node, divisor, loose });
		state.learn(goal);
	}

	#mergeValues(guards: string[], values: Value[], states: State[], node: Node): Value {
		const [first] = values as [Value];
		if (values.every((value) => value === first)) return first;
		const choose = (terms: string[], sort: string): string => {
			let chosen = terms.at(-1) ?? "";
			for (let index = terms.length - 2; index >= 0; index -= 1)
				chosen = ite(guards[index] ?? "true", terms[index] ?? "", chosen);
			return this.#name(chosen, sort);
		};

		const all = <T extends Value["type"]>(type: T): Extract<Value, { type: T }>[] | undefined =>
			values.every((value) => value.type === type) ? (values as Extract<Value, { type: T }>[]) : undefined;
		const numbers = all("number");
		if (numbers) {
			const constant = numbers[0]?.constant;
			if (constant !== undefined && numbers.every((value) => Object.is(value.constant, constant))) return first;
			return {
				type: "number",
				term: choose(
					numbers.map((value, index) => this.#numbers.plain(value, this.#context(states[index]!, node)).term),
					this.#numbers.sort,
				),
			};
		}

		const bigints = all("bigint");
		if (bigints)
			return {
				type: "bigint",
				term: choose(
					bigints.map(({ term }) => term),
					"Int",
				),
			};
		const booleans = all("boolean");
		if (booleans)
			return boolean(
				choose(
					booleans.map(({ term }) => term),
					"Bool",
				),
			);
		if (["null", "undefined", "unset"].includes(first.type) && all(first.type)) return first;
		const functions = all("function");
		if (functions?.every(({ node: code, env }) => code === functions[0]?.node && env === functions[0].env))
			return first;
		const texts = all("text");
		if (texts?.every(({ value }) => value === texts[0]?.value)) return first;
		const tuples = all("tuple");
		const length = tuples?.[0]?.items.length;
		const keys = tuples?.[0]?.keys;
		const shape = JSON.stringify([length, keys]);
		if (
			tuples
			&& length !== undefined
			&& tuples.every((one) => JSON.stringify([one.items.length, one.keys]) === shape)
		) {
			return {
				type: "tuple",
				...(keys && { keys }),
				items: Array.from({ length }, (_, index) =>
					this.#mergeValues(
						guards,
						tuples.map(({ items }) => items[index]!),
						states,
						node,
					)),
			};
		}

		const groups = new Map<unknown, { guard: string; value: Value; state: State }[]>();
		for (const [index, value] of values.entries()) {
			const guard = guards[index] ?? "true";
			const parts: [string, Value][]
				= value.type === "mixed"
					? value.cases.map(([inner, one]) => [this.#name(and([guard, inner]), "Bool"), one])
					: [[guard, value]];
			for (const [inner, one] of parts) {
				let key: unknown = ["function", "gone", "tuple"].includes(one.type) ? one : one.type;
				if (one.type === "text") key = JSON.stringify(one.value);
				const group = groups.get(key) ?? [];
				groups.set(key, group);
				group.push({ guard: inner, value: one, state: states[index]! });
			}
		}

		if (groups.size > MOST_KINDS) throw new Unknown("can't follow a value that can be this many things", node, SMALLER);
		return {
			type: "mixed",
			cases: Array.from(groups.values(), (group): [string, Value] => {
				const inner = group.map(({ guard }) => guard);
				return [
					this.#name(or(inner), "Bool"),
					this.#mergeValues(
						inner,
						group.map(({ value }) => value),
						group.map(({ state }) => state),
						node,
					),
				];
			}),
		};
	}

	#merge(states: State[], node: Node): State | undefined {
		const live = states.filter((state) => !state.dead);
		const [first] = live;
		if (!first) return states[0];
		if (live.length === 1) return first;
		let common = 0;
		while (first.path[common] && live.every(({ path }) => path[common] === first.path[common])) common += 1;
		const conditions = live.map(({ path }) =>
			and(
				path
					.slice(common)
					.filter(({ branch }) => branch)
					.map(({ term }) => term),
			));
		const guards = conditions.map((term) => this.#name(term, "Bool"));
		const store = new Map<Cell, Value>();
		for (const cell of first.store.keys()) {
			const values = live.map((state) => state.store.get(cell));
			if (!values.includes(undefined)) store.set(cell, this.#mergeValues(guards, values as Value[], live, node));
		}

		const path = first.path.slice(0, common);
		for (const [index, state] of live.entries()) {
			for (const { term, branch } of state.path.slice(common))
				if (!branch) path.push({ term: implies(guards[index] ?? "true", term), branch: false });
		}

		if (live.length > 2 || conditions[0] !== not(conditions[1] ?? "")) path.push({ term: or(guards), branch: true });
		return new State(
			path,
			store,
			live.some(({ loose }) => loose),
		);
	}

	async #fork(
		state: State,
		options: [guard: string, run: (state: State) => Promise<Value> | Value][],
		node: Node,
	): Promise<Value> {
		const states: State[] = [];
		for (const [guard, run] of options) {
			if (guard === "false") continue;
			const inner = state.fork(guard);
			const value = await run(inner);
			inner.store.set(RESULT, value);
			states.push(inner);
		}

		return this.#settle(state, states, node);
	}

	#settle(state: State, states: State[], node: Node): Value {
		const merged = this.#merge(states, node);
		if (!merged) {
			state.learn("false");
			return { type: "gone", why: "this line is never reached" };
		}

		const value = merged.store.get(RESULT) ?? UNDEFINED;
		state.become(merged);
		state.store.delete(RESULT);
		return value;
	}

	async #each(
		values: Value[],
		state: State,
		node: Node,
		use: (values: Value[], state: State) => Promise<Value> | Value,
	): Promise<Value> {
		const gone = values
			.map((value) => (value.type === "unset" ? { type: "gone" as const, why: "this has no value yet" } : value))
			.find((value) => value.type === "gone");
		if (gone && !state.dead) throw new Unknown(gone.why, node);
		if (gone) return gone;
		const index = values.findIndex(({ type }) => type === "mixed");
		const value = values[index];
		if (value?.type !== "mixed") return use(values, state);
		this.#follow(node);
		return this.#fork(
			state,
			value.cases.map(([guard, one]) => [
				guard,
				async (inner) => this.#each(values.with(index, one), inner, node, use),
			]),
			node,
		);
	}

	#truth(value: Value, state: State, node: Node): string {
		switch (value.type) {
			case "boolean": {
				return value.term;
			}

			case "number": {
				return this.#numbers.truthy(value, this.#context(state, node));
			}

			case "bigint": {
				return not(`(= ${value.term} 0)`);
			}

			case "text": {
				return String(value.value !== "");
			}

			case "function":
			case "tuple": {
				return "true";
			}

			default: {
				return "false";
			}
		}
	}

	async #test(node: Expression, env: Env, state: State): Promise<string> {
		const value = await this.#evaluate(node, env, state);
		const result = await this.#each([value], state, node, ([one], inner) => boolean(this.#truth(one!, inner, node)));
		return result.type === "boolean" ? this.#name(result.term, "Bool") : "false";
	}

	#numeric(value: Value, node: Node): BigIntValue | NumberValue {
		switch (value.type) {
			case "bigint":
			case "number": {
				return value;
			}

			case "boolean": {
				if (value.term === "true" || value.term === "false")
					return this.#numbers.constant(Number(value.term === "true"));
				return {
					type: "number",
					term: this.#name(
						`(ite ${value.term} ${this.#numbers.constant(1).term} ${this.#numbers.constant(0).term})`,
						this.#numbers.sort,
					),
				};
			}

			case "undefined": {
				return this.#numbers.constant(Number.NaN);
			}

			case "null": {
				return this.#numbers.constant(0);
			}

			default: {
				const what = { function: "a function", text: "a string", tuple: "an object" }[value.type as "function"];
				throw new Unknown(`can't do maths with ${what}`, node, SMALLER);
			}
		}
	}

	#arithmetic(operator: string, left: Value, right: Value, state: State, node: Node): Value {
		const context = this.#context(state, node);
		const a = this.#numeric(left, node);
		const b = this.#numeric(right, node);
		if (!["%", "*", "**", "+", "-", "/"].includes(operator))
			throw new Unknown(`can't work out \`${operator}\``, node, SMALLER);
		if (a.type === "number" && b.type === "number") return this.#numbers.binary(operator, a, b, context);
		if (a.type === "bigint" && b.type === "bigint") return bigBinary(operator, a, b, context);
		context.need("false", "throw", "TypeError: Cannot mix BigInt and other types, use explicit conversions");
		return { type: "gone", why: "this mixes bigints and numbers" };
	}

	#compare(operator: string, left: Value, right: Value, state: State, node: Node): string {
		const a = this.#numeric(left, node);
		const b = this.#numeric(right, node);
		if (a.type === "number" && b.type === "number")
			return this.#numbers.compare(operator, a, b, this.#context(state, node));
		if (a.type === "bigint" && b.type === "bigint") return bigCompare(operator, a.term, b.term);
		if (this.#numbers !== whole)
			throw new Unknown("can't compare a bigint with a number that may have a fraction", node);
		return whole.compare(operator, asNumber(a), asNumber(b), this.#context(state, node));
	}

	#equal(operator: string, left: Value, right: Value, state: State, node: Node): string {
		if (left.type === right.type) {
			if (left.type === "function" || left.type === "tuple")
				throw new Unknown("can't compare functions, arrays or objects", node, SMALLER);
			if (isNothing(left)) return "true";
			if (left.type === "text" && right.type === "text") return String(left.value === right.value);
			return left.type === "boolean" && right.type === "boolean"
				? `(= ${left.term} ${right.term})`
				: this.#compare("===", left, right, state, node);
		}

		if (operator === "===") return "false";
		if (isNothing(left) || isNothing(right)) return String(isNothing(left) && isNothing(right));
		return this.#compare("===", left, right, state, node);
	}

	#same(isStrict: boolean, left: Value, right: Value, state: State, node: Node): string {
		return left.type === "number" && right.type === "number"
			? this.#numbers.same(left, right, isStrict, this.#context(state, node))
			: this.#equal(isStrict ? "===" : "==", left, right, state, node);
	}

	async #binary(operator: string, left: Value, right: Value, state: State, node: Node): Promise<Value> {
		return this.#each([left, right], state, node, ([a, b], inner) => {
			const [one, other] = [a!, b!];
			if (operator.startsWith("==")) return boolean(this.#equal(operator, one, other, inner, node));
			if (operator.startsWith("!="))
				return boolean(not(this.#equal(operator.replace("!", "="), one, other, inner, node)));
			if (["<", "<=", ">", ">="].includes(operator)) return boolean(this.#compare(operator, one, other, inner, node));
			return this.#arithmetic(operator, one, other, inner, node);
		});
	}

	#fromJs(value: unknown, node: Node): Value {
		if (typeof value === "number") return this.#numbers.constant(value);
		if (typeof value === "bigint") return bigConstant(value);
		if (typeof value === "boolean") return boolean(String(value));
		if (typeof value === "string") return { type: "text", value };
		if (value === undefined) return UNDEFINED;
		if (value === null) return { type: "null" };
		if (Array.isArray(value)) return { type: "tuple", items: value.map((item) => this.#fromJs(item, node)) };
		if (typeof value === "object")
			return {
				type: "tuple",
				keys: Object.keys(value),
				items: Object.values(value).map((item) => this.#fromJs(item, node)),
			};
		throw new Unknown(
			`can't read \`${this.#options.program.textOf(node)}\`, because it isn't a number, a bigint or a boolean`,
			node,
		);
	}

	#find(name: string, env: Env | undefined): Cell | undefined {
		for (let current = env; current; current = current.parent) {
			const cell = current.cells.get(name);
			if (cell) return cell;
		}

		return undefined;
	}

	#valueOf(cell: Cell, node: Node, state: State): Value {
		const value = state.store.get(cell);
		if (!value) throw new Unknown(`can't follow \`${cell.name}\``, node, SMALLER);
		const early = unsetIn(value);
		if (!early) return value;
		this.#need(state, not(early), "throw", `ReferenceError: Cannot access '${cell.name}' before initialization`, node);
		const cases = value.type === "mixed" ? value.cases.filter(([, one]) => one.type !== "unset") : [];
		const [only] = cases;
		if (!only) return { type: "gone", why: `\`${cell.name}\` has no value yet` };
		return cases.length === 1 ? only[1] : { type: "mixed", cases };
	}

	#read(node: Node, env: Env, state: State): Value {
		const { traces, reading } = this.#options;
		const cell = node.type === "Identifier" ? this.#find((node as Identifier).name, env) : undefined;
		if (cell) return this.#valueOf(cell, node, state);
		const entity = reading.refs.get(node);
		if (entity?.kind === "value") return this.#fromJs(entity.value, node);
		if (entity?.kind === "function") return { type: "function", node: entity.node, env: undefined };
		if (entity?.kind === "constant") {
			const index = reading.constants.findIndex((one) => one.node === entity.node);
			const value = traces.constants[index];
			return this.#fromJs(typeof value === "object" && value !== null && "value" in value ? value.value : value, node);
		}

		throw new Unknown("can't read this name", node);
	}

	#property(value: Value, name: string, state: State, node: Node): Value {
		if (isNothing(value)) {
			this.#need(
				state,
				"false",
				"throw",
				`TypeError: Cannot read properties of ${value.type} (reading '${name}')`,
				node,
			);
			return { type: "gone", why: "this reads a property of nothing" };
		}

		if (value.type !== "tuple" || !value.keys || name in Object.prototype)
			throw new Unknown(`can't read \`.${name}\` with so many inputs`, node, SMALLER);
		return value.items[value.keys.lastIndexOf(name)] ?? UNDEFINED;
	}

	async #write(pattern: Pattern, value: Value, env: Env, state: State, isNew = false): Promise<void> {
		if (state.dead) return;
		if (pattern.type === "Identifier") {
			const cell = this.#find(pattern.name, env);
			if (!cell) throw new Unknown(`can't follow \`${pattern.name}\``, pattern);
			if (!isNew) this.#valueOf(cell, pattern, state);
			state.store.set(cell, value);
			return;
		}

		if (value.type === "gone" || value.type === "mixed") {
			await this.#each([value], state, pattern, async ([one], inner) => {
				await this.#write(pattern, one!, env, inner, isNew);
				return UNDEFINED;
			});
			return;
		}

		if (pattern.type === "AssignmentPattern") {
			const given = value.type === "undefined" ? await this.#evaluate(pattern.right, env, state) : value;
			await this.#write(pattern.left, given, env, state, isNew);
			return;
		}

		if (pattern.type === "ObjectPattern" && (value.type === "tuple" || isNothing(value))) {
			if (pattern.properties.length === 0) this.#property(value, "", state, pattern);
			for (const property of pattern.properties) {
				if (property.type !== "Property") throw new Unknown("can't read `...` with so many inputs", property, SMALLER);
				await this.#write(
					property.value,
					this.#property(value, nameOf(property.key), state, pattern),
					env,
					state,
					isNew,
				);
			}

			return;
		}

		if (pattern.type !== "ArrayPattern" || value.type !== "tuple" || value.keys)
			throw new Unknown("can't read this kind of destructuring", pattern, SMALLER);
		for (const [index, element] of pattern.elements.entries())
			if (element) await this.#write(element, value.items[index] ?? UNDEFINED, env, state, isNew);
	}

	async #evaluate(node: Expression, env: Env, state: State): Promise<Value> {
		if (state.dead) return { type: "gone", why: "this line is never reached" };
		switch (node.type) {
			case "Identifier": {
				return this.#read(node, env, state);
			}

			case "MemberExpression": {
				if (this.#options.reading.refs.has(node)) return this.#read(node, env, state);
				const value = await this.#evaluate(node.object as Expression, env, state);
				return this.#each([value], state, node, ([one], inner) =>
					this.#property(one!, nameOf(node.property), inner, node));
			}

			case "Literal": {
				return this.#fromJs(node.value, node);
			}

			case "UnaryExpression": {
				const value = await this.#evaluate(node.argument, env, state);
				return this.#each([value], state, node, ([one], inner) => this.#unary(node.operator, one!, inner, node));
			}

			case "BinaryExpression": {
				const left = await this.#evaluate(node.left as Expression, env, state);
				return this.#binary(node.operator, left, await this.#evaluate(node.right, env, state), state, node);
			}

			case "LogicalExpression": {
				const value = await this.#evaluate(node.left, env, state);
				return this.#each([value], state, node, async ([left], inner) => {
					const one = left!;
					const isEmpty = one.type === "null" || one.type === "undefined";
					const test = node.operator === "??" ? String(!isEmpty) : this.#name(this.#truth(one, inner, node), "Bool");
					const keep = node.operator === "&&" ? not(test) : test;
					if (keep === "true") return one;
					if (keep === "false") return this.#evaluate(node.right, env, inner);
					return this.#fork(
						inner,
						[
							[not(keep), async (other) => this.#evaluate(node.right, env, other)],
							[keep, () => (one.type === "boolean" ? boolean(String(node.operator !== "&&")) : one)],
						],
						node,
					);
				});
			}

			case "ConditionalExpression": {
				const test = await this.#test(node.test, env, state);
				if (state.dead) return UNDEFINED;
				if (test === "true") return this.#evaluate(node.consequent, env, state);
				if (test === "false") return this.#evaluate(node.alternate, env, state);
				return this.#fork(
					state,
					[
						[test, async (inner) => this.#evaluate(node.consequent, env, inner)],
						[not(test), async (inner) => this.#evaluate(node.alternate, env, inner)],
					],
					node,
				);
			}

			case "SequenceExpression": {
				let value: Value = UNDEFINED;
				for (const expression of node.expressions) value = await this.#evaluate(expression, env, state);
				return value;
			}

			case "ArrayExpression": {
				const items: Value[] = [];
				for (const element of node.elements) items.push(await this.#evaluate(element as Expression, env, state));
				return { type: "tuple", items };
			}

			case "ObjectExpression": {
				const keys: string[] = [];
				const items: Value[] = [];
				for (const property of node.properties) {
					const value = await this.#evaluate(
						property.type === "SpreadElement" ? property.argument : property.value,
						env,
						state,
					);
					if (property.type === "Property") {
						keys.push(nameOf(property.key));
						items.push(value);
					} else if (value.type === "tuple" && value.keys) {
						keys.push(...value.keys);
						items.push(...value.items);
					} else if (!isNothing(value) && !state.dead) {
						throw new Unknown("can't read `...` with so many inputs", property, SMALLER);
					}
				}

				return { type: "tuple", keys, items };
			}

			case "AssignmentExpression": {
				const isLogical = ["&&=", "??=", "||="].includes(node.operator);
				if (node.operator === "=" || isLogical) {
					const value = await this.#evaluate(
						isLogical
							? ({ ...node, type: "LogicalExpression", operator: node.operator.slice(0, -1) } as Expression)
							: node.right,
						env,
						state,
					);
					await this.#write(node.left, value, env, state);
					return value;
				}

				const before = this.#read(node.left, env, state);
				const value = await this.#binary(
					node.operator.slice(0, -1),
					before,
					await this.#evaluate(node.right, env, state),
					state,
					node,
				);
				await this.#write(node.left, value, env, state);
				return value;
			}

			case "UpdateExpression": {
				const before = this.#read(node.argument, env, state);
				if (state.dead) return before;
				if (before.type !== "bigint" && before.type !== "number" && before.type !== "boolean")
					throw new Unknown(`can't read \`${node.operator}\` here`, node);
				const old = this.#numeric(before, node);
				const after = this.#arithmetic(
					node.operator === "++" ? "+" : "-",
					old,
					old.type === "bigint" ? bigConstant(1n) : this.#numbers.constant(1),
					state,
					node,
				);
				await this.#write(node.argument as Identifier, after, env, state);
				return node.prefix ? after : old;
			}

			case "CallExpression": {
				return this.#callExpression(node, env, state);
			}

			default: {
				if (isFunction(node)) return { type: "function", node, env };
				throw new Unknown(`can't read \`${node.type}\``, node);
			}
		}
	}

	#unary(operator: string, value: Value, state: State, node: Node): Value {
		if (operator === "typeof") {
			const name = value.type === "text" ? "string" : value.type;
			return { type: "text", value: name === "null" || name === "tuple" ? "object" : name };
		}

		if (operator === "!") return boolean(not(this.#name(this.#truth(value, state, node), "Bool")));
		if (operator === "~") throw new Unknown("can't work out `~`", node, SMALLER);
		const one = this.#numeric(value, node);
		if (one.type === "number") return operator === "-" ? this.#numbers.negate(one, this.#context(state, node)) : one;
		if (operator === "-")
			return one.constant === undefined
				? { type: "bigint", term: this.#name(`(- ${one.term})`, "Int") }
				: bigConstant(-one.constant);
		this.#need(state, "false", "throw", "TypeError: Cannot convert a BigInt value to a number", node);
		return { type: "gone", why: "this turns a bigint into a number" };
	}

	async #message(node: Node, env: Env, state: State, isText = false): Promise<void> {
		const expression = node as Expression;
		if (expression.type === "Literal" && typeof expression.value === "string") return;
		const parts = expression.type === "TemplateLiteral" ? expression.expressions : undefined;
		if (parts) for (const part of parts) await this.#message(part, env, state, true);
		else if (expression.type === "NewExpression")
			for (const argument of expression.arguments) await this.#message(argument, env, state, true);
		else if (hasObject(await this.#evaluate(expression, env, state)) && isText)
			throw new Unknown("can't turn an object into text with so many inputs", node, SMALLER);
	}

	#judge(test: string, state: State, node: Node): Value {
		if (state.dead) return UNDEFINED;
		if (this.#dry === 0) this.reaches.push({ node, facts: state.facts });
		this.#need(state, test, "assert", "", node);
		state.store.set(CHECKED, boolean("true"));
		return UNDEFINED;
	}

	async #callExpression(node: CallExpression, env: Env, state: State): Promise<Value> {
		const call = this.#options.reading.calls.get(node);
		if (call?.kind === "any") return this.#input(call.input, state);
		if (call?.kind === "assert" && call.equality) {
			const { isNegated, isStrict } = call.equality;
			const [left, right, message] = node.arguments as [Expression, Expression, Expression?];
			const sides = [await this.#evaluate(left, env, state), await this.#evaluate(right, env, state)];
			if (message) await this.#message(message, env, state);
			const same = await this.#each(sides, state, node, ([a, b], inner) =>
				boolean(this.#same(isStrict, a!, b!, inner, node)));
			const term = same.type === "boolean" ? same.term : "false";
			return this.#judge(this.#name(isNegated ? not(term) : term, "Bool"), state, node);
		}

		if (call?.kind === "assume" || call?.kind === "assert") {
			const [condition, message] = node.arguments;
			const test = await this.#test(condition as Expression, env, state);
			if (message) await this.#message(message, env, state);
			if (state.dead) return UNDEFINED;
			if (call.kind === "assume") {
				state.learn(test);
				return UNDEFINED;
			}

			return this.#judge(test, state, node);
		}

		const callee = call?.kind === "function" ? await this.#evaluate(node.callee as Expression, env, state) : undefined;
		const args: Value[] = [];
		for (const argument of node.arguments) args.push(await this.#evaluate(argument as Expression, env, state));
		if (state.dead) return UNDEFINED;
		if (call?.kind === "math") {
			return this.#each(args, state, node, (values, inner) => {
				if (call.name.startsWith("Number.") && values[0]?.type !== "number") return boolean("false");
				const context = this.#context(inner, node);
				const numbers = (
					call.name.startsWith("Number.") || !["Math.max", "Math.min"].includes(call.name)
						? [values[0] ?? UNDEFINED]
						: values).map((value) => this.#numeric(value, node));
				if (numbers.every((value) => value.type === "number")) return this.#numbers.math(call.name, numbers, context);
				context.need("false", "throw", "TypeError: Cannot convert a BigInt value to a number");
				return { type: "gone", why: "this turns a bigint into a number" };
			});
		}

		return this.#each([callee ?? UNDEFINED], state, node, async ([one], inner) => {
			if (one?.type !== "function") throw new Unknown("can't call this", node);
			return this.#call(one, args, node, inner);
		});
	}

	#input(index: number, state: State): Value {
		const { name, type } = this.#options.reading.inputs[index] ?? { name: "", type: "int" };
		if (type === "number" && this.#numbers === whole)
			throw new Unknown("this input may have a fraction", this.#options.reading.rule);
		const sort = { bigint: "Int", boolean: "Bool", int: this.#numbers.sort, number: this.#numbers.sort }[type];
		const known = this.inputs[index] ?? `in${index}-${name.replaceAll(/\W/g, "_")}`;
		if (!this.inputs[index]) {
			this.#options.solver.declare(`(declare-const ${known} ${sort})`);
			if (sort === "Int") this.#symbols.set(known, new Set([known]));
			this.inputs[index] = known;
		}

		if (type === "bigint") return { type, term: known };
		if (type === "boolean") return boolean(known);
		state.learn(this.#numbers.input(type, known));
		return { type: "number", term: known };
	}

	async #call(code: FunctionValue, args: Value[], node: Node, state: State): Promise<Value> {
		this.#follow(node);
		const { traces, unroll, program } = this.#options;
		const again = this.#frames.findLast((frame) => frame.node === code.node);
		if (again?.summary && again.env !== code.env)
			throw new Unknown(`can't follow how \`${program.textOf(node)}\` calls itself`, node, SMALLER);
		if (again?.summary) return again.summary(args, state, node);
		const key
			= this.#frames.find((frame) => frame.node === code.node)?.key
				?? `${this.#frames.at(-1)?.key ?? ""}>${this.#ids.get(node)}`;
		if (again && !unroll) throw new Unknown(`can't follow how \`${program.textOf(node)}\` calls itself`, node, SMALLER);
		const repeats = this.#frames.filter((frame) => frame.node === code.node).length;
		if (repeats > MOST_UNROLLED)
			throw new Unknown(`\`${program.textOf(node)}\` may call itself more than ${MOST_UNROLLED} times`, node, SMALLER);
		if (again && this.#dry === 0) {
			const { answer } = await this.#options.solver.solve(state.facts, {
				steps: GUESS_STEPS,
				fresh: this.#numbers !== whole,
			});
			if (answer === "unsat") {
				state.learn("false");
				return UNDEFINED;
			}
		}

		if (!unroll && traces.calls.get(key)?.some(({ parent }) => parent !== undefined))
			return this.#alone(async () => this.#recursion(code, args, node, state, key));
		this.#frames.push({ node: code.node, env: code.env, key, summary: undefined });
		try {
			return this.#settle(state, await this.#enter(code, args, state.fork()), node);
		} finally {
			this.#frames.pop();
		}
	}

	async #enter({ node, env: outer }: FunctionValue, args: Value[], state: State): Promise<State[]> {
		const self: Env = { cells: new Map(), parent: outer };
		if (node.type === "FunctionExpression" && node.id) {
			const cell: Cell = { key: keyOf(node.id), name: node.id.name };
			self.cells.set(node.id.name, cell);
			state.store.set(cell, { type: "function", node, env: outer });
		}

		const env: Env = { cells: new Map(), parent: self };
		for (const id of node.params.flatMap((parameter) => bindingsIn(parameter)))
			this.#declare(id, env, state, { type: "unset" });
		for (const [index, parameter] of node.params.entries())
			await this.#write(parameter, args[index] ?? UNDEFINED, env, state, true);

		if (node.body.type !== "BlockStatement") {
			const value = await this.#evaluate(node.body, env, state);
			state.store.set(RESULT, value);
			return [state];
		}

		const { next, returns } = await this.#block(node.body.body, env, state);
		next?.store.set(RESULT, UNDEFINED);
		return next ? [...returns, next] : returns;
	}

	#declare(id: Identifier, env: Env, state: State, value: Value): void {
		const cell: Cell = { key: keyOf(id), name: id.name };
		env.cells.set(id.name, cell);
		state.store.set(cell, value);
	}

	async #block(body: readonly Statement[], parent: Env, state: State): Promise<Flow> {
		const env: Env = { cells: new Map(), parent };
		for (const { id, node } of declaredIn(body))
			this.#declare(id, env, state, node ? { type: "function", node, env } : { type: "unset" });
		return this.#statements(body, env, state);
	}

	async #statements(body: readonly Statement[], env: Env, state: State): Promise<Flow> {
		const flow = flowOf(state);
		for (const statement of body) {
			if (!flow.next || flow.next.dead) break;
			const { next, returns, breaks, continues } = await this.#statement(statement, env, flow.next);
			flow.next = next;
			flow.returns.push(...returns);
			flow.breaks.push(...breaks);
			flow.continues.push(...continues);
		}

		if (flow.next?.dead) flow.next = undefined;
		return flow;
	}

	async #variables(node: Statement, env: Env, state: State): Promise<void> {
		if (node.type !== "VariableDeclaration") return;
		for (const { id, init } of node.declarations) {
			const value = init ? await this.#evaluate(init, env, state) : UNDEFINED;
			if (state.dead) return;
			await this.#write(id, value, env, state, true);
		}
	}

	async #statement(node: Statement, env: Env, state: State): Promise<Flow> {
		switch (node.type) {
			case "BlockStatement": {
				return this.#block(node.body, env, state);
			}

			case "ExpressionStatement": {
				if (!node.directive) await this.#evaluate(node.expression, env, state);
				return flowOf(state);
			}

			case "VariableDeclaration": {
				await this.#variables(node, env, state);
				return flowOf(state);
			}

			case "IfStatement": {
				const test = await this.#test(node.test, env, state);
				if (state.dead) return flowOf(undefined);
				const branch = async (one: Statement | null | undefined, inner: State): Promise<Flow> =>
					one ? this.#block([one], env, inner) : flowOf(inner);
				if (test === "true") return branch(node.consequent, state);
				if (test === "false") return branch(node.alternate, state);
				const yes = await branch(node.consequent, state.fork(test));
				const no = await branch(node.alternate, state.fork(not(test)));
				return {
					next: this.#merge(
						[yes.next, no.next].filter((one) => one !== undefined),
						node,
					),
					returns: [...yes.returns, ...no.returns],
					breaks: [...yes.breaks, ...no.breaks],
					continues: [...yes.continues, ...no.continues],
				};
			}

			case "ReturnStatement": {
				const value = node.argument ? await this.#evaluate(node.argument, env, state) : UNDEFINED;
				state.store.set(RESULT, value);
				return { ...flowOf(undefined), returns: state.dead ? [] : [state] };
			}

			case "ThrowStatement": {
				await this.#message(node.argument, env, state);
				this.#need(state, "false", "throw", "it throws", node);
				return flowOf(undefined);
			}

			case "TryStatement": {
				return this.#try(node, env, state);
			}

			case "SwitchStatement": {
				return this.#switch(node, env, state);
			}

			case "DoWhileStatement": {
				const { next, returns, breaks, continues } = await this.#block([node.body], env, state);
				const again = this.#join([next, ...continues], node);
				const rest = again ? await this.#alone(async () => this.#loop(node, env, again)) : flowOf(undefined);
				return { ...flowOf(this.#join([rest.next, ...breaks], node)), returns: [...returns, ...rest.returns] };
			}

			case "BreakStatement": {
				return { ...flowOf(undefined), breaks: [state] };
			}

			case "ContinueStatement": {
				return { ...flowOf(undefined), continues: [state] };
			}

			case "ForStatement":
			case "WhileStatement": {
				return this.#alone(async () => this.#loop(node, env, state));
			}

			default: {
				return flowOf(state);
			}
		}
	}

	#join(states: (State | undefined)[], node: Node): State | undefined {
		const live = states.filter((state) => state && !state.dead) as State[];
		return live.length > 0 ? this.#merge(live, node) : undefined;
	}

	async #try(node: TryStatement, env: Env, state: State): Promise<Flow> {
		const outer = this.#thrown;
		const thrown: State[] = [];
		this.#thrown = thrown;
		this.#tries += 1;
		let flow: Flow;
		try {
			flow = await this.#block(node.block.body, env, state);
		} finally {
			this.#thrown = outer;
			this.#tries -= 1;
		}

		const caught = this.#join(thrown, node);
		if (!caught || !node.handler) return flow;
		const inner: Env = { cells: new Map(), parent: env };
		for (const id of node.handler.param ? bindingsIn(node.handler.param) : [])
			this.#declare(id, inner, caught, { type: "gone", why: "can't read a caught error with so many inputs" });
		const { next, returns, breaks, continues } = await this.#block(node.handler.body.body, inner, caught);
		return {
			next: this.#join([flow.next, next], node),
			returns: [...flow.returns, ...returns],
			breaks: [...flow.breaks, ...breaks],
			continues: [...flow.continues, ...continues],
		};
	}

	async #switch(node: SwitchStatement, outer: Env, state: State): Promise<Flow> {
		const value = await this.#evaluate(node.discriminant, outer, state);
		const env: Env = { cells: new Map(), parent: outer };
		for (const { id } of declaredIn(node.cases.flatMap(({ consequent }) => consequent)))
			this.#declare(id, env, state, { type: "unset" });
		const starts: State[][] = node.cases.map(() => []);
		const waiting = state.fork();
		for (const [index, { test }] of node.cases.entries()) {
			if (!test || waiting.dead) continue;
			const other = await this.#evaluate(test, env, waiting);
			const result = await this.#binary("===", value, other, waiting, test);
			if (waiting.dead || result.type !== "boolean") break;
			const isSame = this.#name(result.term, "Bool");
			if (isSame !== "false") starts[index]?.push(waiting.fork(isSame));
			waiting.become(waiting.fork(not(isSame)));
			if (isSame === "true") waiting.learn("false");
		}

		const exits: (State | undefined)[] = [];
		const last = node.cases.findIndex(({ test }) => !test);
		if (last === -1) exits.push(waiting);
		else starts[last]?.push(waiting);
		const all = flowOf(undefined);
		for (const [index, { consequent }] of node.cases.entries()) {
			const start = this.#join([all.next, ...(starts[index] ?? [])], node);
			all.next = undefined;
			if (!start) continue;
			const { next, returns, breaks, continues } = await this.#statements(consequent, env, start);
			all.next = next;
			exits.push(...breaks);
			all.returns.push(...returns);
			all.continues.push(...continues);
		}

		return { ...all, next: this.#join([...exits, all.next], node) };
	}

	async #round(node: Loop, env: Env, head: State): Promise<Round> {
		this.#follow(node);
		const test = node.test ? await this.#test(node.test, env, head) : "true";
		const leave = test === "true" ? undefined : head.fork(not(test));
		const inside = head.fork(test);
		const flow = head.dead || test === "false" ? flowOf(undefined) : await this.#block([node.body], env, inside.fork());
		const ends = [...(flow.next ? [flow.next] : []), ...flow.continues];
		if (node.type === "ForStatement" && node.update)
			for (const end of ends) await this.#evaluate(node.update, env, end);
		return { test, leave, inside, ends: ends.filter((end) => !end.dead), flow };
	}

	async #alone<T>(work: () => Promise<T>): Promise<T> {
		const outer = this.#thrown;
		this.#thrown = undefined;
		try {
			return await work();
		} finally {
			this.#thrown = outer;
		}
	}

	async #loop(node: Loop, outer: Env, state: State): Promise<Flow> {
		const env: Env = { cells: new Map(), parent: outer };
		if (node.type === "ForStatement" && node.init) {
			if (node.init.type === "VariableDeclaration") {
				for (const { id } of declaredIn([node.init])) this.#declare(id, env, state, { type: "unset" });
				await this.#variables(node.init, env, state);
			} else {
				await this.#evaluate(node.init, env, state);
			}
		}

		if (state.dead) return flowOf(undefined);
		const unrolled = await this.#unroll(node, env, state.fork(), this.#options.unroll && this.#dry === 0);
		if (unrolled) return unrolled;
		if (this.#options.unroll && this.#dry === 0)
			throw new Unknown(`this loop may go around more than ${MOST_UNROLLED} times`, node, SMALLER);
		if (this.#numbers !== whole)
			throw new Unknown("can't follow a loop unless every number in it is whole", node, SMALLER);
		return this.#invariants(node, env, state);
	}

	async #unroll(node: Loop, env: Env, start: State, ask: boolean): Promise<Flow | undefined> {
		const [claims, reaches] = [this.claims.length, this.reaches.length];
		const exits: State[] = [];
		const returns: State[] = [];
		let state: State | undefined = start;
		for (let count = 0; state && count <= MOST_UNROLLED; count += 1) {
			if (ask && count > 0) {
				const { answer } = await this.#options.solver.solve(state.facts, {
					steps: GUESS_STEPS,
					fresh: this.#numbers !== whole,
				});
				if (answer === "unsat") return { ...flowOf(this.#merge(exits, node)), returns };
				if (answer === "unknown") break;
			}

			const { test, leave, ends, flow }: Round = await this.#round(node, env, state);
			if (
				!ask
				&& ((test !== "true" && test !== "false") || (ends.length > 0 && flow.breaks.length + flow.returns.length > 0))
			)
				break;
			if (leave) exits.push(leave);
			exits.push(...flow.breaks);
			returns.push(...flow.returns);
			state = this.#merge(ends, node);
			if (!state) return { ...flowOf(this.#merge(exits, node)), returns };
		}

		this.#undo(claims, reaches);
		return undefined;
	}

	async #changed(node: Loop, env: Env, before: State): Promise<Set<Cell>> {
		const changed = new Set<Cell>();
		this.#dry += 1;
		try {
			for (;;) {
				const { size } = changed;
				const head = this.#havoc(before, changed, node);
				const start = new Map(head.store);
				const { ends } = await this.#round(node, env, head);
				for (const { store } of ends)
					for (const cell of before.store.keys())
						if (cell !== RESULT && store.get(cell) !== start.get(cell)) changed.add(cell);
				if (changed.size === size) return changed;
			}
		} finally {
			this.#dry -= 1;
		}
	}

	#anything(value: Value | undefined, state: State, name: string): Value {
		switch (value?.type) {
			case "number": {
				const term = this.fresh("Int");
				state.learn(`(and (<= (- ${LIMIT}) ${term}) (<= ${term} ${LIMIT}))`);
				return { type: "number", term };
			}

			case "bigint": {
				return { type: "bigint", term: this.fresh("Int") };
			}

			case "boolean": {
				return boolean(this.fresh("Bool"));
			}

			default: {
				return { type: "gone", why: `can't follow \`${name}\`, because its type changes` };
			}
		}
	}

	#havoc(before: State, changed: Set<Cell>, node: Node): State {
		const head = before.fork();
		head.loose = true;
		for (const cell of changed) {
			const value = before.store.get(cell);
			if (value && unsetIn(value)) throw new Unknown(`\`${cell.name}\` may have no value yet in this loop`, node);
			head.store.set(cell, this.#anything(value, head, cell.name));
		}

		return head;
	}

	#termOf(value: Value | undefined, state: State, node: Node): string {
		if (value?.type === "number") return this.#numbers.plain(value, this.#context(state, node)).term;
		return value?.type === "bigint" || value?.type === "boolean" ? value.term : "0";
	}

	async #keep(guesses: Guess[], states: { state: State; read: Read }[]): Promise<Guess[]> {
		const { solver } = this.#options;
		let kept = guesses;
		for (const { state, read } of states) {
			while (kept.length > 0) {
				const goals = kept.map((one) => this.#name(one.term(read), "Bool"));
				const { answer, values } = await solver.solve([...state.facts, not(and(goals))], {
					steps: GUESS_STEPS,
					values: goals,
				});
				if (answer === "unsat") break;
				if (answer === "sat" && values.includes("false")) {
					kept = kept.filter((_, index) => values[index] !== "false");
					continue;
				}

				const proved: Guess[] = [];
				for (const [index, one] of kept.entries()) {
					const result = await solver.solve([...state.facts, not(goals[index] ?? "false")], { steps: GUESS_STEPS });
					if (result.answer === "unsat") proved.push(one);
				}

				kept = proved;
				break;
			}
		}

		return kept;
	}

	#tableFor(node: Loop, env: Env, before: State, changed: Set<Cell>): { table: Table; cells: Map<string, Cell> } {
		const { replay, traces } = this.#options;
		const id = this.#ids.get(node) ?? -1;
		const seen = [...(replay.variables.get(id) ?? []), CHECKED.key];
		const cells = new Map<string, Cell>([[CHECKED.key, CHECKED]]);
		for (let current: Env | undefined = env; current; current = current.parent)
			for (const cell of current.cells.values()) cells.set(cell.key, cell);
		const usable = seen
			.map((key, index) => ({ key, index, cell: cells.get(key) }))
			.filter(({ cell }) => {
				const value = cell && before.store.get(cell);
				if (value?.type === "number")
					return !value.ratio && (value.constant === undefined || Number.isSafeInteger(value.constant));
				return value?.type === "bigint" || value?.type === "boolean";
			});
		const variables = usable.map(({ key, cell }): Variable => ({ key, changed: changed.has(cell!) }));
		const pick = (row: unknown[] | undefined): unknown[] => usable.map(({ index }) => row?.[index]);
		const rows: Row[] = [];
		const steps: Table["steps"] = [];
		for (const run of traces.loops.get(`${this.#frames.at(-1)?.key ?? ""}|${id}`) ?? []) {
			if (rows.length > MOST_ROWS) break;
			const entry = pick(run[0]);
			const first = run.slice(0, ROWS_OF_ONE);
			for (const [index, row] of first.entries()) {
				if (index > 0) steps.push([rows.length - 1, rows.length]);
				rows.push({ now: pick(row), entry });
			}

			if (run.length > ROWS_OF_ONE) rows.push({ now: pick(run.at(-1)), entry });
		}

		return { table: { variables, rows, steps }, cells };
	}

	async #invariants(node: Loop, env: Env, before: State): Promise<Flow> {
		const changed = await this.#changed(node, env, before);
		if (this.#dry > 0) {
			const head = this.#havoc(before, changed, node);
			const { leave, flow } = await this.#round(node, env, head);
			return { ...flowOf(this.#merge([...(leave ? [leave] : []), ...flow.breaks], node)), returns: flow.returns };
		}

		this.#settleNumbers(before, before, changed, node);
		const { table, cells } = this.#tableFor(node, env, before, changed);
		const { facts, measures } = guess(table);
		const entries = new Map(
			table.variables.map(({ key }) => [key, this.#termOf(before.store.get(cells.get(key)!), before, node)]),
		);
		const reader
			= (state: State): Read =>
				(key, entry) =>
					entry ? (entries.get(key) ?? "0") : this.#termOf(state.store.get(cells.get(key)!), state, node);
		let kept = await this.#keep(facts, [{ state: before, read: reader(before) }]);
		const [claims, reaches] = [this.claims.length, this.reaches.length];
		for (;;) {
			const head = this.#havoc(before, changed, node);
			const start = head.fork();
			const read = reader(start);
			for (const fact of kept) head.learn(this.#name(fact.term(read), "Bool"));
			const { leave, inside, ends, flow } = await this.#round(node, env, head);
			for (const end of ends) this.#settleNumbers(before, end, changed, node);
			for (const end of ends)
				for (const [cell, value] of start.store)
					if (!changed.has(cell) && cell !== RESULT && end.store.get(cell) !== value)
						throw new Unknown(`can't follow \`${cell.name}\` in this loop`, node, SMALLER);
			const held = await this.#keep(
				kept,
				ends.map((state) => ({ state, read: reader(state) })),
			);
			if (held.length < kept.length) {
				kept = held;
				this.#undo(claims, reaches);
				continue;
			}

			await this.#mustEnd(
				node,
				measures,
				{ inside, read },
				ends.map((state) => ({ state, read: reader(state) })),
			);
			return { ...flowOf(this.#merge([...(leave ? [leave] : []), ...flow.breaks], node)), returns: flow.returns };
		}
	}

	#settleNumbers(before: State, state: State, changed: Set<Cell>, node: Node): void {
		for (const cell of changed) {
			const type = before.store.get(cell)?.type;
			if (type !== "number" && type !== "bigint" && type !== "boolean") continue;
			const value = state.store.get(cell);
			if (value?.type !== type) throw new Unknown(`can't follow \`${cell.name}\`, because its type changes`, node);
			if (value.type === "number") state.store.set(cell, this.#numbers.plain(value, this.#context(state, node)));
		}
	}

	async #mustEnd(
		node: Loop,
		measures: Guess[],
		{ inside, read }: { inside: State; read: Read },
		ends: { state: State; read: Read }[],
	): Promise<void> {
		const { solver } = this.#options;
		for (const measure of [...measures, { text: "0", term: () => "0" }]) {
			const start = this.#name(measure.term(read), "Int");
			const positive = await solver.solve([...inside.facts, `(< ${start} 0)`], { steps: GUESS_STEPS });
			if (positive.answer !== "unsat") continue;
			let smaller = true;
			for (const end of ends) {
				const { answer } = await solver.solve([...end.state.facts, `(>= ${measure.term(end.read)} ${start})`], {
					steps: GUESS_STEPS,
				});
				smaller &&= answer === "unsat";
				if (!smaller) break;
			}

			if (smaller) return;
		}

		this.claims.push({
			kind: "ends",
			facts: inside.facts,
			goal: "false",
			why: "can't show that this loop ends",
			node,
			divisor: undefined,
			loose: true,
		});
	}

	async #recursion(code: FunctionValue, args: Value[], node: Node, state: State, key: string): Promise<Value> {
		const { traces, program, solver } = this.#options;
		const name = program.textOf(node);
		if (this.#numbers !== whole)
			throw new Unknown(`can't follow how \`${name}\` calls itself unless every number in it is whole`, node, SMALLER);
		if (this.#frames.some(({ summary }) => summary))
			throw new Unknown("can't follow a function that calls itself inside another one", node, SMALLER);
		const records = traces.calls.get(key) ?? [];
		const ids = code.node.params.filter((parameter) => parameter.type === "Identifier");
		const resultType = typeof records.find(({ finished }) => finished)?.result;
		if (
			ids.length !== code.node.params.length
			|| args.length !== ids.length
			|| args.some(({ type }) => !["bigint", "boolean", "number"].includes(type))
			|| !["bigint", "boolean", "number"].includes(resultType)
		) {
			throw new Unknown(`can't follow how \`${name}\` calls itself`, node, SMALLER);
		}

		const keys = ids.map((id) => keyOf(id));
		const rootOf = (index: number): unknown[] => {
			let current = records[index];
			while (current?.parent !== undefined) current = records[current.parent];
			return current?.args ?? [];
		};

		const before = guess({
			variables: keys.map((one) => ({ key: one, changed: true })),
			rows: records.map(({ args: now }, index) => ({ now, entry: rootOf(index) })),
			steps: records.flatMap(({ parent }, index): [number, number][] =>
				parent === undefined ? [] : [[parent, index]]),
		});
		const after = guess({
			variables: [...keys.map((one) => ({ key: one, changed: false })), { key: RESULT.key, changed: true }],
			rows: records
				.filter(({ finished }) => finished)
				.map(({ args: now, result }) => ({ now: [...now, result], entry: [] })),
			steps: [],
		});
		const roots = args.map((value) => this.#termOf(value, state, node));
		const reader
			= (values: Value[], where: State, result?: Value): Read =>
				(one, entry) => {
					if (entry) return roots[keys.indexOf(one)] ?? "0";
					return this.#termOf(one === RESULT.key ? result : values[keys.indexOf(one)], where, node);
				};

		const like: Value
			= resultType === "number"
				? { type: "number", term: "0" }
				: resultType === "bigint"
					? { type: "bigint", term: "0" }
					: boolean("false");
		let kept = { before: await this.#keep(before.facts, [{ state, read: reader(args, state) }]), after: after.facts };
		const [claims, reaches] = [this.claims.length, this.reaches.length];
		for (;;) {
			const head = state.fork();
			head.loose = true;
			const values = args.map((value, index) => this.#anything(value, head, ids[index]?.name ?? ""));
			const read = reader(values, head);
			for (const fact of kept.before) head.learn(this.#name(fact.term(read), "Bool"));
			const calls: { state: State; args: Value[] }[] = [];
			const level = this.#frames.length;
			let length = 1;
			const promise: Summary = (inner, where, at) => {
				if (inner.length !== args.length || inner.some(({ type }, index) => type !== args[index]?.type))
					throw new Unknown(`can't follow how \`${name}\` calls itself`, at, SMALLER);
				for (const [cell, value] of state.store)
					if (cell !== CHECKED && cell !== RESULT && where.store.get(cell) !== value)
						throw new Unknown(`\`${name}\` calls itself and changes \`${cell.name}\``, at, SMALLER);
				const plain = inner.map((value) =>
					value.type === "number" ? this.#numbers.plain(value, this.#context(where, at)) : value);
				length = Math.max(length, this.#frames.length - level);
				if (this.#dry === 0) calls.push({ state: where.fork(), args: plain });
				where.loose = true;
				const result = this.#anything(like, where, name);
				for (const fact of kept.after) where.learn(this.#name(fact.term(reader(plain, where, result)), "Bool"));
				return result;
			};

			this.#frames.push({ node: code.node, env: code.env, key, summary: promise });
			const start = new Map(head.store);
			let ends: State[];
			try {
				ends = await this.#enter(code, values, head);
			} finally {
				this.#frames.pop();
			}

			for (const { store } of ends) {
				for (const [cell, value] of state.store)
					if (cell !== CHECKED && cell !== RESULT && store.get(cell) !== (start.get(cell) ?? value))
						throw new Unknown(`\`${name}\` calls itself and changes \`${cell.name}\``, node, SMALLER);
			}

			for (const end of ends) {
				const result = end.store.get(RESULT);
				if (result?.type !== like.type)
					throw new Unknown(`can't follow what \`${name}\` returns, because its type changes`, node, SMALLER);
				if (result.type === "number") end.store.set(RESULT, this.#numbers.plain(result, this.#context(end, node)));
			}

			const holds = {
				before: await this.#keep(
					kept.before,
					calls.map((call) => ({ state: call.state, read: reader(call.args, call.state) })),
				),
				after: await this.#keep(
					kept.after,
					ends.map((end) => ({ state: end, read: reader(values, end, end.store.get(RESULT)) })),
				),
			};
			if (holds.before.length < kept.before.length || holds.after.length < kept.after.length) {
				kept = holds;
				this.#undo(claims, reaches);
				continue;
			}

			let shallow = false;
			for (const measure of before.measures) {
				const size = this.#name(measure.term(read), "Int");
				let smaller = true;
				for (const call of calls) {
					const next = measure.term(reader(call.args, call.state));
					const { answer } = await solver.solve(
						[...call.state.facts, not(and([`(>= ${next} 0)`, `(< ${next} ${size})`]))],
						{ steps: GUESS_STEPS },
					);
					smaller &&= answer === "unsat";
				}

				if (!smaller) continue;
				shallow = true;
				const root = measure.term(reader(args, state));
				const { answer } = await solver.solve(
					[...state.facts, not(and([`(>= ${root} 0)`, `(< ${root} ${Math.floor(DEEPEST / length)})`]))],
					{ steps: GUESS_STEPS },
				);
				if (answer !== "unsat") continue;
				this.notes.add(
					`\`${name}\` calls itself up to ${DEEPEST.toLocaleString("en")} deep, and the stack has room for that`,
				);
				const result = this.#anything(like, state, name);
				state.loose = true;
				for (const fact of kept.after) state.learn(this.#name(fact.term(reader(args, state, result)), "Bool"));
				return result;
			}

			throw new Unknown(
				shallow
					? `\`${name}\` can call itself more than ${DEEPEST.toLocaleString("en")} deep, and the stack may not have room for that`
					: `can't show that \`${name}\` stops calling itself`,
				node,
				shallow ? `\`assume\` a range that keeps it under ${DEEPEST.toLocaleString("en")} calls` : SMALLER,
			);
		}
	}

	async run(): Promise<void> {
		const { rule } = this.#options.reading;
		const state = new State([], new Map([[CHECKED, boolean("false")]]), false);
		this.#frames.push({ node: rule, env: undefined, key: "", summary: undefined });
		for (const end of await this.#enter({ type: "function", node: rule, env: undefined }, [], state)) {
			this.#need(
				end,
				(end.store.get(CHECKED) as BooleanValue).term,
				"reach",
				"finishes without reaching an assertion",
				rule,
			);
		}
	}

	symbolsOf(term: string): string[] {
		const found = new Set<string>();
		for (const [token] of term.matchAll(/[\w@$.-]+/g))
			for (const symbol of this.#symbols.get(token) ?? []) found.add(symbol);
		return [...found];
	}

	fresh(sort: string): string {
		this.#count += 1;
		const name = `v${this.#count}`;
		this.#options.solver.declare(`(declare-const ${name} ${sort})`);
		if (sort === "Int") this.#symbols.set(name, new Set([name]));
		return name;
	}
}
