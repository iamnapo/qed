import { Inserter } from "./insert.ts";
import { placeOf, type Program, type Reading } from "./reader.ts";
import { textsIn } from "./real.ts";
import { bindingsIn, declaredIn, isFunction, type FunctionNode } from "./syntax.ts";

import type { Expression, Identifier, Node, Pattern, SpreadElement, Statement, VariableDeclaration } from "acorn";

import type { Texts } from "./outside.ts";

export const keyOf = (id: Node): string => {
	const { line, column } = placeOf(id);
	return `${(id as Identifier).name}$${line}$${column}`;
};

export type Source = { url: string; name: string; texts: Texts };
export type Copy = { rule: string; outside: string; waits: boolean; constants: Source[] };
export type Replay = { copy: Copy; nodes: Node[]; variables: Map<number, string[]> };

type Variable = { key: string; start: number };
type Scope = {
	names: Map<string, Variable>;
	parent: Scope | undefined;
	owner: FunctionNode | undefined;
	isSwitch?: boolean;
};

class Printer {
	readonly #reading: Reading;

	readonly #program: Program;

	#owner: FunctionNode | undefined;

	readonly nodes: Node[];

	readonly variables = new Map<number, string[]>();

	constructor(reading: Reading, program: Program, nodes: Node[]) {
		this.#reading = reading;
		this.nodes = nodes;
		this.#program = program;
	}

	#id(node: Node): number {
		this.nodes.push(node);
		return this.nodes.length - 1;
	}

	#find(name: string, scope: Scope | undefined): Variable | undefined {
		for (let current = scope; current; current = current.parent) {
			const found = current.names.get(name);
			if (found) return found;
		}

		return undefined;
	}

	#declare(scope: Scope, id: Identifier): string {
		const key = keyOf(id);
		scope.names.set(id.name, { key, start: id.start });
		return key;
	}

	#function(node: FunctionNode, parent: Scope | undefined): string {
		const outer = this.#owner;
		this.#owner = node;
		const self: Scope = { names: new Map(), parent, owner: node };
		const own = node.type === "FunctionExpression" && node.id ? this.#declare(self, node.id) : undefined;
		const scope: Scope = { names: new Map(), parent: self, owner: node };
		for (const id of node.params.flatMap((parameter) => bindingsIn(parameter))) this.#declare(scope, id);
		const printed = node.params.map((parameter) => this.#pattern(parameter, scope));
		const body
			= node.body.type === "BlockStatement"
				? this.#block(node.body.body, scope, node === this.#reading.rule)
				: `{ $.at = ${this.#id(node.body)}; return ${this.#expression(node.body, scope)}; }`;
		this.#owner = outer;
		const code = `$.name(${this.#id(node)}, (${printed.join(", ")}) => ${body}, ${JSON.stringify(this.#program.textOf(node))})`;
		return own ? `(() => { const ${own} = ${code}; return ${own}; })()` : code;
	}

	#block(body: Statement[], parent: Scope, top = false): string {
		const scope: Scope = { names: new Map(), parent, owner: this.#owner };
		const declared = declaredIn(body);
		for (const { id } of declared) this.#declare(scope, id);
		const functions: string[] = [];
		for (const { node, id } of declared)
			if (node) functions.push(`const ${keyOf(id)} = ${this.#function(node, scope)};`);
		const statements = body.map((statement) => {
			const code = this.#statement(statement, scope);
			const seen
				= top && statement.type === "VariableDeclaration" && statement.kind === "const"
					? declaredIn([statement]).map(({ id }) => `$.see(${JSON.stringify(id.name)}, ${keyOf(id)});`)
					: [];
			return [code, ...seen].join("\n");
		});
		return `{\n${[...functions, ...statements].join("\n")}\n}`;
	}

	#variables(node: VariableDeclaration, scope: Scope): string {
		return `${node.kind} ${node.declarations.map(({ id, init }) => `${this.#pattern(id, scope)}${init ? ` = ${this.#expression(init, scope)}` : ""}`).join(", ")}`;
	}

	#key(key: Node): string {
		const { name, value } = key as { name?: string; value?: unknown };
		return JSON.stringify(name ?? String(value));
	}

	#pattern(node: Pattern | null, scope: Scope | undefined): string {
		switch (node?.type) {
			case "ArrayPattern": {
				return `[${node.elements.map((element) => this.#pattern(element, scope)).join(", ")}]`;
			}

			case "ObjectPattern": {
				const printed = node.properties.map((property) =>
					property.type === "Property" ? `${this.#key(property.key)}: ${this.#pattern(property.value, scope)}` : "");
				return `{ ${printed.join(", ")} }`;
			}

			case "AssignmentPattern": {
				return `${this.#pattern(node.left, scope)} = ${this.#expression(node.right, scope)}`;
			}

			default: {
				return node ? (this.#find((node as Identifier).name, scope)?.key ?? "") : "";
			}
		}
	}

	#head(id: number, scope: Scope, start: number): string {
		const seen: Variable[] = [];
		const values: string[] = [];
		let limit = start;
		let owner: FunctionNode | undefined = this.#owner;
		for (let current: Scope | undefined = scope; current; current = current.parent) {
			if (current.owner !== owner) {
				limit = owner?.start ?? 0;
				owner = current.owner;
			}

			for (const variable of current.names.values()) {
				if (variable.start >= limit && current !== scope) continue;
				seen.push(variable);
				const isSafe = owner === this.#owner && !current.isSwitch;
				values.push(isSafe ? variable.key : `$.peek(() => ${variable.key})`);
			}
		}

		this.variables.set(
			id,
			seen.map(({ key }) => key),
		);
		return `$.head(l${id}, [${values.join(", ")}])`;
	}

	#statement(node: Statement, scope: Scope): string {
		const at = `$.at = ${this.#id(node)};`;
		switch (node.type) {
			case "BlockStatement": {
				return this.#block(node.body, scope);
			}

			case "ExpressionStatement": {
				return node.directive ? "" : `${at} ${this.#expression(node.expression, scope)};`;
			}

			case "IfStatement": {
				return `${at} if (${this.#expression(node.test, scope)}) ${this.#block([node.consequent], scope)}${node.alternate ? ` else ${this.#block([node.alternate], scope)}` : ""}`;
			}

			case "ReturnStatement": {
				return `${at} return ${node.argument ? this.#expression(node.argument, scope) : "undefined"};`;
			}

			case "ThrowStatement": {
				return `${at} throw ${this.#message(node.argument, scope)};`;
			}

			case "VariableDeclaration": {
				return `${at} ${this.#variables(node, scope)};`;
			}

			case "WhileStatement": {
				const id = this.#id(node);
				const inner: Scope = { names: new Map(), parent: scope, owner: this.#owner };
				return `${at} { const l${id} = $.loop(${id}); while (${this.#head(id, inner, node.start)}, ${this.#expression(node.test, scope)}) ${this.#block([node.body], scope)} }`;
			}

			case "DoWhileStatement": {
				const id = this.#id(node);
				const inner: Scope = { names: new Map(), parent: scope, owner: this.#owner };
				return `${at} { const l${id} = $.loop(${id}); do ${this.#block([node.body], scope)} while (${this.#head(id, inner, node.start)}, ${this.#expression(node.test, scope)}); }`;
			}

			case "SwitchStatement": {
				const inner: Scope = { names: new Map(), parent: scope, owner: this.#owner, isSwitch: true };
				for (const { id } of declaredIn(node.cases.flatMap(({ consequent }) => consequent))) this.#declare(inner, id);
				const cases = node.cases.map(({ test, consequent }) => {
					const body = consequent.map((statement) => this.#statement(statement, inner)).join("\n");
					return `${test ? `case ${this.#expression(test, inner)}` : "default"}: ${body}`;
				});
				return `${at} switch (${this.#expression(node.discriminant, scope)}) { ${cases.join("\n")} }`;
			}

			case "TryStatement": {
				const inner: Scope = { names: new Map(), parent: scope, owner: this.#owner };
				const { param, body } = node.handler!;
				const caught = param ? `let ${this.#declare(inner, param as Identifier)} = $error;` : "";
				return `${at} try ${this.#block(node.block.body, scope)} catch ($error) { $.caught($error); ${caught} ${this.#block(body.body, inner)} }`;
			}

			case "ForStatement": {
				const id = this.#id(node);
				const inner: Scope = { names: new Map(), parent: scope, owner: this.#owner };
				if (node.init?.type === "VariableDeclaration")
					for (const { id: name } of declaredIn([node.init])) this.#declare(inner, name);
				let init = "";
				if (node.init)
					init
						= node.init.type === "VariableDeclaration"
							? this.#variables(node.init, inner)
							: this.#expression(node.init, inner);
				const test = node.test ? this.#expression(node.test, inner) : "true";
				return `${at} { const l${id} = $.loop(${id}); for (${init}; ${this.#head(id, inner, node.start)}, ${test}; ${node.update ? `$.at = ${this.#id(node.update)}, ${this.#expression(node.update, inner)}` : ""}) ${this.#block([node.body], inner)} }`;
			}

			case "BreakStatement": {
				return "break;";
			}

			case "ContinueStatement": {
				return "continue;";
			}

			default: {
				return "";
			}
		}
	}

	#message(node: Node, scope: Scope | undefined): string {
		const expression = node as Expression;
		if (expression.type === "Literal")
			return typeof expression.value === "string"
				? JSON.stringify(expression.value)
				: this.#expression(expression, scope);
		if (expression.type === "NewExpression")
			return `new ${(expression.callee as Identifier).name}(${expression.arguments.map((argument) => this.#message(argument, scope)).join(", ")})`;
		return this.#expression(expression, scope);
	}

	#expression(node: Expression | SpreadElement, scope: Scope | undefined): string {
		switch (node.type) {
			case "Identifier": {
				return this.#name(node, scope);
			}

			case "MemberExpression": {
				return this.#reading.refs.has(node)
					? this.#name(node, scope)
					: `(${this.#expression(node.object as Expression, scope)}).${(node.property as Identifier).name}`;
			}

			case "ObjectExpression": {
				const printed = node.properties.map((property) =>
					property.type === "Property"
						? `${this.#key(property.key)}: ${this.#expression(property.value, scope)}`
						: `...${this.#expression(property.argument, scope)}`);
				return `({ ${printed.join(", ")} })`;
			}

			case "TemplateLiteral": {
				return `\`${node.quasis.map(({ value }, index) => `${value.raw}${node.expressions[index] ? `\${${this.#expression(node.expressions[index], scope)}}` : ""}`).join("")}\``;
			}

			case "Literal": {
				return this.#program.textOf(node);
			}

			case "UnaryExpression": {
				return `(${node.operator} ${this.#expression(node.argument, scope)})`;
			}

			case "BinaryExpression":
			case "LogicalExpression": {
				return `(${this.#expression(node.left as Expression, scope)} ${node.operator} ${this.#expression(node.right, scope)})`;
			}

			case "ConditionalExpression": {
				return `(${this.#expression(node.test, scope)} ? ${this.#expression(node.consequent, scope)} : ${this.#expression(node.alternate, scope)})`;
			}

			case "SequenceExpression": {
				return `(${node.expressions.map((expression) => this.#expression(expression, scope)).join(", ")})`;
			}

			case "ArrayExpression": {
				return `[${node.elements.map((element) => this.#expression(element!, scope)).join(", ")}]`;
			}

			case "AssignmentExpression": {
				return `(${this.#pattern(node.left, scope)} ${node.operator} ${this.#expression(node.right, scope)})`;
			}

			case "UpdateExpression": {
				const name = this.#pattern(node.argument as Pattern, scope);
				return node.prefix ? `(${node.operator}${name})` : `(${name}${node.operator})`;
			}

			case "CallExpression": {
				return this.#call(node, scope);
			}

			default: {
				return isFunction(node) ? this.#function(node, scope) : "undefined";
			}
		}
	}

	#name(node: Node, scope: Scope | undefined): string {
		const local = node.type === "Identifier" ? this.#find((node as Identifier).name, scope) : undefined;
		if (local) return local.key;
		const entity = this.#reading.refs.get(node);
		if (entity?.kind === "constant")
			return `$.constants[${this.#reading.constants.findIndex((one) => one.node === entity.node)}]`;
		if (entity?.kind === "function") return `f${this.#reading.functions.findIndex((one) => one.node === entity.node)}`;
		if (entity?.kind === "global") return entity.name;
		return entity?.kind === "value" ? `(${Object.is(entity.value, -0) ? "-0" : String(entity.value)})` : "undefined";
	}

	#call(node: Extract<Expression, { type: "CallExpression" }>, scope: Scope | undefined): string {
		const call = this.#reading.calls.get(node);
		if (call?.kind === "any") return `$.input(${call.input})`;
		if (call?.kind === "math")
			return `${call.name}(${node.arguments.map((argument) => this.#expression(argument, scope)).join(", ")})`;
		const values = (): string => node.arguments.map((argument) => this.#expression(argument, scope)).join(", ");
		if (call?.kind === "assume") return `$.assume(${values()})`;
		if (call?.kind === "assert" && call.equality) {
			const [left, right, message] = node.arguments as [Expression, Expression, Expression?];
			const args = [this.#expression(left, scope), this.#expression(right, scope)];
			if (message) args.push(this.#message(message, scope));
			return `$.judge(${this.#id(node)}, ${JSON.stringify(call.url)}, ${JSON.stringify(call.path)})(${args.join(", ")})`;
		}

		if (call?.kind === "assert") {
			const [condition, message] = node.arguments;
			return `$.assert(${this.#id(node)}, ${this.#expression(condition as Expression, scope)}${message ? `, ${this.#message(message, scope)}` : ""})`;
		}

		return `$.call(${[this.#id(node), this.#expression(node.callee as Expression, scope), values()].filter((part) => part !== "").join(", ")})`;
	}

	print(): string {
		const { direct, functions, rule } = this.#reading;
		const printed = functions
			.slice(0, direct.functions)
			.map(({ node }, index) => `const f${index} = ${this.#function(node, undefined)};`);
		return `(function ($) { "use strict";\n${printed.join("\n")}\nreturn ${this.#function(rule, undefined)}; })`;
	}
}

export const replayOf = (reading: Reading, program: Program): Replay => {
	const nodes: Node[] = [];
	const printer = new Printer(reading, program, nodes);
	const inserted = new Inserter(reading, program, nodes).print();
	return {
		copy: {
			rule: reading.runOnly ? inserted.rule : printer.print(),
			outside: inserted.constants,
			waits: reading.waits,
			constants: reading.constants.map(({ node, name }) => ({
				url: placeOf(node).url,
				name,
				texts: textsIn(program, reading.refs, node),
			})),
		},
		nodes,
		variables: printer.variables,
	};
};
