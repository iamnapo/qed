import { statSync } from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { changed, LOCAL, placeNow, textOf } from "./builtins.ts";
import { Executor, type Claim } from "./execute.ts";
import { boxesOf, countOf, listsOf, samplesOf, type Box, type Rows } from "./inputs.ts";
import { double, DOUBLES, whole, ZERO, type Numbers } from "./model.ts";
import { findRule, placeOf, Program, Reader, Unknown, type Input, type Reading } from "./reader.ts";
import { changedBy, mustBeReal, outsideOf, Replaced, textsIn, type Outside } from "./real.ts";
import { replayOf, type Replay } from "./replay.ts";
import { STARTED } from "./run.ts";
import { runnerFor, type Runner } from "./runner.ts";
import { failsHere } from "./settle.ts";
import { isClass, isFunction } from "./syntax.ts";
import { describe, type ReplayReport, type Trace } from "./trace.ts";
import { Missing, open, split, warm, type Solver } from "./z3.ts";

import type { CallSiteObject } from "node:util";

import type { Expression, Node } from "acorn";

import type { Failure, Loaded, Place, Request } from "./child.ts";

const MOST_RUNS = 100_000;
const MOST_REPLACED = 20;
const PATIENCE = 30;
const FIRST_LOOK = 200;
const SECOND_LOOK = 10_000;
const CONFIRM_LIMIT = 1000;
const TRIES = 3;
const EXHAUSTIVE_LIMIT = 60_000;
const REPLAY_STEPS = 200_000;
const FIRST_STEPS = 3_000_000;
const SPLIT_STEPS = 1_000_000;
const MOST_SPLITS = 64;
const MOST_SHOWN = 1000;

type Result = { notes: string[] };
type Proof = {
	program: Program;
	reading: Reading;
	runner: Runner;
	request: Omit<Request, "lists" | "patience" | "rows" | "tries">;
	replay: Replay;
	boxes: Box[];
	real: () => unknown;
};

class Broken extends Error {}

export const show = (value: unknown): string => {
	if (typeof value === "bigint") return `${value}n`;
	if (typeof value === "string") return JSON.stringify(value);
	if (Array.isArray(value)) return `[${value.map((item) => show(item)).join(", ")}]`;
	return Object.is(value, -0) ? "-0" : String(value);
};

const inputsAs = (inputs: readonly Input[], values: readonly unknown[]): string =>
	inputs.map(({ name }, index) => `${name} = ${show(values[index])}`).join(", ") || "any input";

const where = (program: Program | undefined, place: Place | undefined): string => {
	if (!place) return "";
	const file = place.url.startsWith("file:") ? path.relative(process.cwd(), fileURLToPath(place.url)) : place.url;
	const line = program?.lineAt(place);
	return `\n\n  ${line ? `${line}\n  ` : ""}at ${file}:${place.line}:${place.column + 1}`;
};

const fail = (message: string, place: Place | undefined): Error => {
	const stack = place ? `${message}\n    at ${place.url}:${place.line}:${place.column + 1}` : message;
	return Object.defineProperty(new Error(message), "stack", { value: stack });
};

const requestOf = (
	program: Program,
	reading: Reading,
	code: string,
	url: string,
	{ copy }: Replay,
): Proof["request"] => ({
	rule: { url, code, text: program.textOf(reading.rule) },
	functions: [...reading.functions, ...reading.classes].map(({ name, node, url: from }) => ({
		url: from,
		name,
		text: program.textOf(node),
		isClass: isClass(node),
	})),
	outside: reading.runOnly && copy.constants,
	assertions: reading.assertions.length,
	waits: reading.waits,
});

const callPlace = (node: Node): Place => {
	const { callee } = node as Extract<Expression, { type: "CallExpression" }>;
	return placeOf(callee.type === "MemberExpression" ? callee.property : callee);
};

const samePlace = (left: Place, right: Place): boolean =>
	left.url === right.url && left.line === right.line && left.column === right.column;

const retrace = async ({ runner, replay }: Proof, inputs: unknown[]): Promise<Trace | undefined> => {
	const request = { ...replay.copy, certain: false, recursive: false, steps: REPLAY_STEPS * 100, rows: [inputs] };
	try {
		const report = await runner.replay(request, 10_000);
		return report?.runs[0];
	} catch {
		return undefined;
	}
};

const failing = ({ reading, real }: Proof, rows: Rows): Promise<unknown[] | undefined> =>
	failsHere(real, rows, {
		waits: reading.waits,
		logs: reading.refs.values().some((one) => one.kind === "global" && one.name.startsWith("console.")),
		patience: SECOND_LOOK,
	});

const notHere = ({ reading }: Proof, inputs: unknown[]): Unknown =>
	new Unknown(
		`for ${inputsAs(reading.inputs, inputs)}, this code gives another result in this test than on its own`,
		reading.rule,
		"look for something that the test, its hooks or its setup files replace",
	);

const mustHoldHere = async (proof: Proof, rows: Rows): Promise<void> => {
	const inputs = await failing(proof, rows);
	if (inputs) throw notHere(proof, inputs);
};

const explain = async (proof: Proof, failure: Failure): Promise<Broken | Unknown> => {
	const { replay, reading, program } = proof;
	if (!(await failing(proof, { rows: [failure.inputs] }))) return notHere(proof, failure.inputs);
	const trace = await retrace(proof, failure.inputs);
	const node = trace && (trace.outcome === "assert" || trace.outcome === "throw") ? replay.nodes[trace.at] : undefined;
	const place = node ? placeOf(node) : failure.place;
	const what = failure.assertion ? "not true" : `throws ${failure.message}`;
	const said = failure.assertion && failure.message ? `: ${failure.message}` : "";
	const seen = (trace?.locals ?? [])
		.filter(([name, value]) => value !== undefined && reading.inputs.every((input) => input.name !== name))
		.map(([name, value]) => `${name} = ${show(value)}`)
		.map((line) => (line.length > MOST_SHOWN ? `${line.slice(0, MOST_SHOWN)}…` : line));
	return new Broken(
		`${what} for ${inputsAs(reading.inputs, failure.inputs)}${said}${where(program, place ?? placeOf(reading.rule))}${seen.length > 0 ? `\n\n  ${seen.join("\n  ")}` : ""}`,
		{ cause: place ?? placeOf(reading.rule) },
	);
};

const neverEnds = ({ reading, program, replay }: Proof, trace: Trace, inputs: unknown[]): Broken => {
	const place = placeOf(replay.nodes[trace.at] ?? reading.rule);
	return new Broken(`never ends for ${inputsAs(reading.inputs, inputs)}${where(program, place)}`, { cause: place });
};

const stopped = (rule: Node): Unknown =>
	new Unknown(
		"running the inputs took too long, or the process that ran them stopped",
		rule,
		"`assume` a smaller range",
	);

const mustSettle = (reading: Reading, program: Program, inputs: unknown[] | undefined): void => {
	if (inputs)
		throw new Broken(
			`never ends for ${inputsAs(reading.inputs, inputs)}: it waits for a promise that nothing settles${where(program, placeOf(reading.rule))}`,
			{ cause: placeOf(reading.rule) },
		);
};

const nothing = (reading: Reading, program: Program, inputs: unknown[]): Broken =>
	new Broken(
		`checks nothing for ${inputsAs(reading.inputs, inputs)}: it finishes without reaching an assertion${where(program, placeOf(reading.rule))}\n\n  Use \`assume\` to leave inputs out.`,
		{ cause: placeOf(reading.rule) },
	);

const limitsOf = (limits: Iterable<string>): string[] => [...new Set(limits)].map((limit) => `limit: ${limit}`);

const different = (reading: Reading): Unknown =>
	new Unknown(
		"the code that runs isn't the code in the file",
		reading.rule,
		"run the tests again, without anything that changes the code while it loads",
	);

const mustNotChange = (name: string | undefined): void => {
	if (name !== undefined)
		throw new Unknown(
			`something changes \`${name}\`, which is outside the proof`,
			undefined,
			"make it inside the function, or don't change it",
		);
};

const mustReach = (reading: Reading, program: Program, reached: Place[]): void => {
	const missed = reading.assertions.find((node) => reached.every((place) => !samePlace(place, callPlace(node))));
	if (missed)
		throw new Broken(`no input reaches this assertion, so it checks nothing${where(program, placeOf(missed))}`, {
			cause: placeOf(missed),
		});
};

const endless = async (
	{ runner, replay, reading, program, ...rest }: Proof,
	inputs: unknown[],
): Promise<Broken | undefined> => {
	if (reading.shared) return undefined;
	const report = await runner.replay(
		{ ...replay.copy, certain: true, recursive: false, steps: REPLAY_STEPS, rows: [inputs] },
		10_000,
	);
	const trace = report?.runs[0];
	return trace?.outcome === "endless"
		? neverEnds({ runner, replay, reading, program, ...rest }, trace, inputs)
		:	undefined;
};

const oddIndex = ({ nodes }: Replay, id: number): Unknown =>
	isFunction(nodes[id])
		? new Unknown("can't read a function as text", nodes[id])
		:	new Unknown("can't read this: the `[…]` takes a number, or the name of an ordinary property", nodes[id]);

class Hidden extends Unknown {}

const mustNotHide = (reading: Reading, hidden: Failure | undefined): void => {
	if (!hidden) return;
	const { place, inputs } = hidden;
	const node = reading.assertions.find((one) => place && samePlace(place, callPlace(one)));
	throw new Hidden(
		`this assertion fails for ${inputsAs(reading.inputs, inputs)}, but a \`try\` or another assertion hides it`,
		node ?? reading.rule,
		"move it out of there",
	);
};

const runAll = async (proof: Proof): Promise<Result> => {
	const { boxes, reading, program, request, runner, replay } = proof;
	const lists = listsOf(boxes);
	const total = countOf(boxes);
	let report = await runner.run({ ...request, lists, patience: FIRST_LOOK, tries: 1 }, EXHAUSTIVE_LIMIT * 2);
	const [first] = report?.slow ?? [];
	if (first && !reading.waits) {
		const stuck = await endless(proof, first);
		if (stuck) throw stuck;
		report = await runner.run({ ...request, lists, patience: SECOND_LOOK, tries: 1 }, EXHAUSTIVE_LIMIT * 2);
	}

	const slow = report ? report.slow[0] : first;
	if (slow)
		throw new Unknown(`ran out of time on ${inputsAs(reading.inputs, slow)}`, reading.rule, "`assume` a smaller range");
	if (!report) throw stopped(reading.rule);
	if (report.different !== undefined) throw different(reading);
	mustNotChange(report.altered);
	mustSettle(reading, program, report.pending);
	mustNotHide(reading, report.hidden);
	if (report.failure) throw await explain(proof, report.failure);
	if (report.unchecked) throw nothing(reading, program, report.unchecked);
	mustReach(reading, program, report.reached);
	let recursed = false;
	if (reading.runOnly || reading.recursive || reading.followed) {
		const deep = await runner.replay(
			{ ...replay.copy, certain: false, recursive: true, steps: Number.POSITIVE_INFINITY, lists },
			EXHAUSTIVE_LIMIT * 2,
		);
		if (!deep?.finished)
			throw new Unknown("ran out of time checking every call and index", reading.rule, "`assume` a smaller range");
		if (deep.odd !== undefined) throw oddIndex(replay, deep.odd);
		if (deep.strayed)
			throw new Unknown(`can't follow every step for ${inputsAs(reading.inputs, deep.strayed)}`, reading.rule);
		({ recursed } = deep);
		if (deep.deep)
			throw new Unknown(
				`calls itself more than 1,000 deep for ${inputsAs(reading.inputs, deep.deep)}, and the stack may not have room for that`,
				reading.rule,
				"`assume` a smaller range",
			);
	}

	return {
		notes: [
			`ran all ${total.toLocaleString("en")} combinations`,
			...limitsOf(reading.limits),
			...(recursed ? ["limit: it calls itself up to 1,000 deep, and the stack has room for that"] : []),
		],
	};
};

const valueOf = (text: string): unknown => {
	if (text === "true" || text === "false") return text === "true";
	if (/^\d+$/.test(text)) return BigInt(text);
	if (/^\(- \d+\)$/.test(text)) return -BigInt(text.slice(3, -1));
	if (text.startsWith("(_ ")) {
		const [, name = ""] = split(text.slice(1, -1));
		return (
			{ "+oo": Number.POSITIVE_INFINITY, "+zero": 0, "-oo": Number.NEGATIVE_INFINITY, "-zero": -0 }[name] ?? Number.NaN
		);
	}

	const bits = split(text.slice(1, -1))
		.slice(1)
		.map((part) =>
			part.startsWith("#x")
				? [...part.slice(2)].map((digit) => Number.parseInt(digit, 16).toString(2).padStart(4, "0")).join("")
				:	part.slice(2))
		.join("");
	const view = new DataView(new ArrayBuffer(8));
	view.setBigUint64(0, BigInt(`0b${bits}`));
	return view.getFloat64(0);
};

const describeClaim = (program: Program, claim: Claim): string => {
	if (claim.kind === "assert") return "can't prove this assertion";
	if (claim.kind === "throw") return `can't rule out that this throws ${claim.why}`;
	if (claim.kind === "reach") return "can't show that every input reaches an assertion";
	if (claim.kind === "ends") return claim.why;
	const { callee } = claim.node as Extract<Expression, { type: "CallExpression" }>;
	const code = `\`${program.textOf(claim.why === ZERO ? callee : claim.node)}\``;
	return claim.loose
		? `can't follow every path, so ${code} ${claim.why.replace("can", "may")}`
		:	`${code} ${claim.why}`;
};

class Attempt {
	readonly #proof: Proof;

	readonly #solver: Solver;

	readonly #executor: Executor;

	readonly #isWhole: boolean;

	constructor(proof: Proof, solver: Solver, numbers: Numbers, traces: ReplayReport, unroll: boolean) {
		this.#proof = proof;
		this.#solver = solver;
		this.#isWhole = numbers === whole;
		const { program, reading, replay } = proof;
		this.#executor = new Executor({ program, reading, numbers, solver, replay, traces, unroll });
	}

	async #check(claim: Claim, isLost: boolean): Promise<void> {
		const { program, reading } = this.#proof;
		const values = reading.inputs.map((_, index) => this.#executor.inputs[index] ?? "0");
		const facts = [...claim.facts, `(not ${claim.goal})`];
		const steps = this.#isWhole || isLost ? FIRST_STEPS : undefined;
		let found = await this.#solver.solve(facts, { steps, values, fresh: !this.#isWhole });
		if (found.answer === "unknown" && steps !== undefined) {
			if (isLost || (claim.divisor && (await this.#split(claim, claim.divisor)))) return;
			found = await this.#solver.solve(facts, { values, fresh: true });
		}

		if (found.answer === "unsat") return;
		if (found.answer === "sat")
			await this.#confirm(
				claim,
				found.values.map((text, index) => this.#toInput(text, index)),
			);
		const gaveUp = found.answer === "unknown" ? ": Z3 gave up" : "";
		let tip = "`assume` a smaller range: with at most 100,000 combinations, every one is run";
		if (claim.why === ZERO) {
			const call = reading.calls.get(claim.node);
			const operator = call?.kind === "assert" && call.equality?.isNegated ? "!==" : "===";
			tip = `if that doesn't matter to you, use \`assert.ok(a ${operator} b)\``;
		} else if (claim.kind === "whole" && !claim.loose) {
			tip = "`assume` a smaller range, so that every step gives a whole number up to 2^53";
		}

		throw new Unknown(`${describeClaim(program, claim)}${gaveUp}`, claim.node, tip);
	}

	#toInput(text: string, index: number): unknown {
		const value = valueOf(text);
		const type = this.#proof.reading.inputs[index]?.type;
		return typeof value === "bigint" && type !== "bigint" ? Number(value) : value;
	}

	async #confirm(claim: Claim, inputs: unknown[]): Promise<void> {
		const { reading, program, runner, request } = this.#proof;
		const report = await runner.run(
			{ ...request, rows: [inputs], patience: CONFIRM_LIMIT, tries: 1 },
			EXHAUSTIVE_LIMIT,
		);
		if (!report) throw stopped(reading.rule);
		mustNotHide(reading, report.hidden);
		if (report.failure) throw await explain(this.#proof, report.failure);
		const [slow] = report.slow;
		const stuck = slow && (await endless(this.#proof, slow));
		if (stuck) throw stuck;
		if (claim.kind === "reach" && report.unchecked) throw nothing(reading, program, inputs);
		if (claim.kind === "whole" || claim.loose || slow) return;
		throw new Unknown(
			`qed is wrong about this line: it expected ${inputsAs(reading.inputs, inputs)} to break it, and it doesn't`,
			claim.node,
			"please report it at https://github.com/iamnapo/qed/issues",
		);
	}

	async #split(claim: Claim, divisor: bigint): Promise<boolean> {
		const symbols = this.#executor.symbolsOf(claim.goal);
		const total = Number(divisor) ** symbols.length;
		if (symbols.length === 0 || total > MOST_SPLITS) return false;
		const parts = symbols.map((symbol) => ({ symbol, part: this.#executor.fresh("Int") }));
		for (let index = 0; index < total; index += 1) {
			let rest = index;
			const facts = parts.map(({ symbol, part }) => {
				const remainder = rest % Number(divisor);
				rest = Math.floor(rest / Number(divisor));
				return `(= ${symbol} (+ (* ${divisor} ${part}) ${remainder}))`;
			});
			const { answer } = await this.#solver.solve([...claim.facts, ...facts, `(not ${claim.goal})`], {
				steps: SPLIT_STEPS,
			});
			if (answer !== "unsat") return false;
		}

		return true;
	}

	async #reach(reached: Place[]): Promise<void> {
		const { reading, program, runner, request } = this.#proof;
		for (const node of reading.assertions) {
			if (reached.some((place) => samePlace(place, callPlace(node)))) continue;
			let unsure = false;
			for (const reach of this.#executor.reaches) {
				if (reach.node !== node) continue;
				const values = reading.inputs.map((_, index) => this.#executor.inputs[index] ?? "0");
				const { answer, values: found } = await this.#solver.solve(reach.facts, {
					steps: FIRST_STEPS,
					values,
					fresh: !this.#isWhole,
				});
				if (answer === "unsat") continue;
				unsure = true;
				if (answer === "unknown") continue;
				const report = await runner.run(
					{
						...request,
						rows: [found.map((text, index) => this.#toInput(text, index))],
						patience: CONFIRM_LIMIT,
						tries: 1,
					},
					EXHAUSTIVE_LIMIT,
				);
				if (!report) throw stopped(reading.rule);
				mustNotHide(reading, report.hidden);
				if (report.failure) throw await explain(this.#proof, report.failure);
				reached.push(...report.reached);
				if (reached.some((place) => samePlace(place, callPlace(node)))) break;
			}

			if (unsure && reached.every((place) => !samePlace(place, callPlace(node))))
				throw new Unknown("can't find an input that reaches this assertion", node);
		}

		mustReach(reading, program, reached);
	}

	async run(reached: Place[]): Promise<Result> {
		await this.#executor.run();
		const { claims, notes } = this.#executor;
		let first: Unknown | undefined;
		for (const claim of claims) {
			try {
				await this.#check(claim, first !== undefined);
			} catch (error) {
				if (!(error instanceof Unknown) || error instanceof Hidden) throw error;
				first ??= error;
			}
		}

		if (first) throw first;
		await this.#reach(reached);
		return { notes: limitsOf([...notes, ...this.#proof.reading.outside]) };
	}
}

const search = async (
	proof: Proof,
	constants: unknown[],
): Promise<{ reached: Place[]; kept: unknown[][]; slow: unknown[] | undefined }> => {
	const { runner, request, reading, program, boxes } = proof;
	const rows = samplesOf(reading.inputs, boxes, constants);
	const report = await runner.run({ ...request, rows, patience: PATIENCE, tries: TRIES }, EXHAUSTIVE_LIMIT);
	if (!report) throw stopped(reading.rule);
	if (report.different !== undefined) throw different(reading);
	mustNotChange(report.altered);
	mustSettle(reading, program, report.pending);
	mustNotHide(reading, report.hidden);
	if (report.failure) throw await explain(proof, report.failure);
	for (const inputs of report.slow) {
		const stuck = await endless(proof, inputs);
		if (stuck) throw stuck;
	}

	if (report.unchecked) throw nothing(reading, program, report.unchecked);
	return { reached: [...report.reached], kept: report.kept, slow: report.slow[0] };
};

const literalsIn = ({ rule, functions }: Reading, constants: unknown[]): unknown[] => {
	const found: unknown[] = [...constants];
	const visit = (value: unknown): void => {
		if (typeof value !== "object" || value === null) return;
		if ((value as Node).type === "Literal") found.push((value as { value?: unknown }).value);
		else for (const child of Object.values(value)) visit(child);
	};

	for (const node of [rule, ...functions.map((one) => one.node)]) visit(node);
	return found;
};

const proofOf = (
	program: Program,
	url: string,
	reading: Reading,
	code: string,
	runner: Runner,
	real: () => unknown,
): Omit<Proof, "boxes"> => {
	const replay = replayOf(reading, program);
	return { program, reading, runner, real, request: requestOf(program, reading, code, url, replay), replay };
};

const mustBeReadable = (program: Program, reading: Reading, values: readonly unknown[]): void => {
	const names = new Set<string>();
	const unchanged = (name: string, node: Node): void => {
		const change = program.changeOf(node);
		if (change) throw changedBy(name, change);
	};

	if (reading.runOnly) for (const { name, node } of [...reading.functions, ...reading.classes]) unchanged(name, node);
	for (const [index, value] of values.entries()) {
		const constant = reading.constants[index];
		if (typeof value !== "object" || value === null || !constant) continue;
		if (!("isData" in value && value.isData))
			throw new Unknown(
				"can't read this value",
				constant.node,
				"from outside, a proof can use plain objects, arrays, maps, sets, strings, numbers and bigints of a normal size",
			);
		if (!reading.runOnly && !("value" in value) && index < reading.direct.constants) {
			reading.runOnly = new Unknown(
				"can't read an object with so many inputs",
				constant.node,
				"`assume` a smaller range",
			);
			reading.shared = true;
		}

		unchanged(constant.name, constant.node);
		names.add(`\`${constant.name || "the default export"}\``);
	}

	if (names.size === 0) return;
	const limit = `nothing changes ${[...names].join(", ")} after the files load`;
	reading.outside.add(limit);
	reading.limits.add(limit);
};

const mustStayReal = async (
	program: Program,
	reading: Reading,
	runner: Runner,
	rule: () => unknown,
): Promise<() => void> => {
	const outside = outsideOf(program, reading, rule);
	const seen = await runner.look(
		outside.map(({ entity: { name, node } }) => ({
			url: placeOf(node).url,
			name,
			texts: textsIn(program, reading.refs, node),
		})),
	);
	if (!seen) throw new Unknown("the process that runs the inputs stopped", reading.rule);
	const check = (now: readonly Outside[]): void => {
		mustBeReal(program, now, seen);
		if (reading.limits.has(LOCAL) && runner.place !== placeNow())
			throw new Unknown("the time zone or the language changed after this file loaded", reading.rule);
	};

	check(outside);
	for (const [index, { entity }] of outside.entries())
		if (entity.kind !== "constant" && !seen[index]?.isReadable)
			throw new Unknown(
				`\`${entity.name || "the default export"}\` keeps something that its code doesn't show`,
				entity.node,
				"make that value inside the function, or give it as a parameter",
			);
	return () => {
		check(outsideOf(program, reading, rule));
	};
};

const hasLoop = (replay: Replay): boolean => replay.variables.size > 0;

const decide = async (
	solver: Solver,
	program: Program,
	site: Place,
	real: () => unknown,
	runner: Runner,
): Promise<{ reading: Reading; result: Result }> => {
	const { rule, code, outer } = findRule(program, site, textOf(real));
	let reading: Reading;
	try {
		({ reading } = new Reader(program, rule, outer));
	} catch (error) {
		if (error instanceof Unknown && error.reading) {
			const [other] = await Promise.allSettled([mustStayReal(program, error.reading, runner, real)]);
			if (other.status === "rejected" && other.reason instanceof Replaced) throw other.reason;
		}

		throw error;
	}

	if (reading.assertions.length === 0)
		throw new Broken(
			`checks nothing: it has no assertion${where(program, placeOf(rule))}\n\n  Say what should be true with \`assert.ok\`.`,
			{ cause: placeOf(rule) },
		);
	const mustBeTheSame = await mustStayReal(program, reading, runner, real);
	let partial = proofOf(program, site.url, reading, code, runner, real);
	const replayed = async (rows: unknown[][]): Promise<ReplayReport> => {
		const report = await runner.replay(
			{ ...partial.replay.copy, certain: false, recursive: reading.recursive, steps: REPLAY_STEPS / 20, rows },
			EXHAUSTIVE_LIMIT,
		);
		if (!report) throw stopped(rule);
		if (rows.length === 0 && !report.finished)
			throw new Unknown("ran out of time working out the top-level `const`s", rule);
		mustBeReadable(program, reading, report.constants);
		if (report.odd !== undefined) throw oddIndex(partial.replay, report.odd);
		if (report.strange !== undefined)
			throw new Unknown(
				"this isn't the value that it gets when the file loads, so something may change it",
				reading.constants[report.strange]?.node,
			);
		return report;
	};

	let traces = await replayed([]);
	if (reading.runOnly) partial = proofOf(program, site.url, reading, code, runner, real);
	const constants = new Map(reading.constants.map(({ node }, index) => [node, traces.constants[index]]));
	const proof: Proof = { ...partial, boxes: boxesOf(reading, constants) };
	if (countOf(proof.boxes) <= MOST_RUNS) {
		const result = await runAll(proof);
		await mustHoldHere(proof, { lists: listsOf(proof.boxes) });
		mustBeTheSame();
		return { reading, result };
	}

	const { reached, kept, slow } = await search(proof, literalsIn(reading, traces.constants));
	if (reading.runOnly) throw reading.runOnly;
	if (hasLoop(proof.replay) || reading.recursive) traces = await replayed(kept);
	const attempts: [Numbers, boolean][]
		= reading.inputs.some(({ type }) => type === "number")
			? [[double, false]]
			:	[
				[whole, false],
				[double, false],
			];
	if (hasLoop(proof.replay) || reading.recursive) attempts.splice(1, 0, [attempts[0]?.[0] ?? whole, true]);
	let first: Unknown | undefined;
	for (const [numbers, unroll] of attempts) {
		solver.reset();
		if (numbers === double) for (const line of DOUBLES) solver.declare(line);
		try {
			const result = await new Attempt(proof, solver, numbers, traces, unroll).run(reached);
			await mustHoldHere(proof, { rows: kept });
			mustBeTheSame();
			return { reading, result };
		} catch (error) {
			if (!(error instanceof Unknown) || error instanceof Hidden) throw error;
			first ??= error;
		}
	}

	if (slow && first)
		throw new Unknown(`ran out of time on ${inputsAs(reading.inputs, slow)}, and ${first.message}`, rule, first.tip);
	throw first ?? new Unknown("can't prove this", rule);
};

const isNew = (file: string): boolean =>
	file.startsWith("file:")
	&& (statSync(new URL(file), { throwIfNoEntry: false })?.ctimeMs ?? Number.POSITIVE_INFINITY) > STARTED;

const mustBeBuiltIn = (name: string | undefined): void => {
	if (name) throw new Unknown(`something replaced \`${name}\``);
};

const programs = new WeakMap<Loaded, Program>();
const programFor = (loaded: Loaded): Program => {
	const program = programs.get(loaded) ?? new Program(loaded);
	programs.set(loaded, program);
	return program;
};

export const prepare = (
	site: CallSiteObject | undefined,
): ((rule: () => unknown, say: (message: string) => void, signal: AbortSignal | undefined) => Promise<void>) => {
	const name = site?.scriptName ?? "";
	const url = path.isAbsolute(name) ? pathToFileURL(name).href : name;
	const runner = url.startsWith("file:") ? runnerFor(url) : undefined;
	warm();
	return async (rule, say, signal) => {
		const place: Place = { url, line: site?.lineNumber ?? 0, column: (site?.columnNumber ?? 1) - 1 };
		let program: Program | undefined;
		let solver: Solver | undefined;
		let forget: (() => void) | undefined;
		try {
			solver = await open();
			signal?.addEventListener("abort", () => solver?.stop(), { once: true });
			if (signal?.aborted) solver.stop();
			if (!runner) throw new Unknown("can't find the file of this proof");
			forget = runnerFor(url).watch(solver.pid);
			const replaced: Record<string, string> = {};
			const names = new Set<string>();
			let tries = 0;
			const attempt = async (one: Runner, z3: Solver): Promise<Awaited<ReturnType<typeof decide>>> => {
				let loaded: Loaded;
				try {
					loaded = await one.loaded;
				} catch (error) {
					throw new Unknown(`can't load the file again to run it: ${(error as Error).message.replace(/^Error: /, "")}`);
				}

				const edited = Object.keys(loaded.files).find((file) => isNew(file));
				if (edited)
					throw new Unknown(
						`\`${path.basename(fileURLToPath(edited))}\` changed after the tests started`,
						undefined,
						"run them again",
					);
				mustBeBuiltIn(loaded.changed ?? changed());
				program = programFor(loaded);
				const done = await decide(z3, program, place, rule, one);
				mustBeBuiltIn(changed());
				return done;
			};

			let decided: Awaited<ReturnType<typeof decide>> | undefined;
			while (!decided) {
				try {
					decided = await attempt(runnerFor(url, replaced), solver);
				} catch (error) {
					if (error instanceof Unknown && error.reading && replaced[error.place?.url ?? ""])
						throw new Unknown(
							`can't read what this test puts in the place of \`${[...names].at(-1)}\``,
							undefined,
							"use a plain function there, as in `() => 2`",
						);
					if (!(error instanceof Replaced)) throw error;
					if (tries >= MOST_REPLACED)
						throw new Unknown(
							`can't follow how this test replaces \`${error.message}\``,
							undefined,
							"use a plain function that needs nothing from around it",
						);
					tries += 1;
					names.add(error.message);
					replaced[error.url] = error.code;
				}
			}

			const { reading, result } = decided;
			for (const one of names) say(`uses \`${one}\` as this test replaces it`);
			for (const text of reading.assumptions) say(`assumes ${text}`);
			for (const note of result.notes) say(note);
		} catch (error) {
			if (error instanceof Missing) throw fail(error.message, undefined);
			if (error instanceof Broken) throw fail(error.message, error.cause as Place);
			const {
				place: at = place,
				message,
				tip,
			}
				= error instanceof Unknown
					? error
					: (
						new Unknown(
							`qed itself failed on this code: ${describe(error)}`,
							undefined,
							"make it shorter if it's very long, or report it at https://github.com/iamnapo/qed/issues",
						)
					);
			throw fail(`I don't know: ${message}${where(program, at)}${tip ? `\n\n  Try this: ${tip}.` : ""}`, at);
		} finally {
			solver?.stop();
			forget?.();
		}
	};
};
