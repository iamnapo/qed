import { placeOf, type Entity, type Program, type Reading } from "./reader.ts";
import { childrenOf, declaredIn, type FunctionNode } from "./syntax.ts";

import type { AnyNode, ForStatement, Node } from "acorn";

type Print = (node: AnyNode) => string;

export class Inserter {
	readonly #reading: Reading;

	readonly #program: Program;

	readonly #pieces: Node[];

	readonly #name: string;

	readonly #nodes: Node[];

	#text = "";

	#caught: string | undefined;

	readonly #node: Print = (node) => {
		const entity = this.#reading.refs.get(node);
		if (entity) return this.#outside(entity) ?? this.#text.slice(node.start, node.end);
		switch (node.type) {
			case "ArrowFunctionExpression":
			case "FunctionDeclaration":
			case "FunctionExpression": {
				return this.#function(node);
			}

			case "AssignmentPattern": {
				return this.#inside(node, (child) => (child === node.right ? this.#inner(child) : this.#node(child)));
			}

			case "PropertyDefinition": {
				return this.#inside(node, (child) => {
					if (child === node.value) return this.#inner(child);
					return node.computed && child === node.key ? this.#key(child) : this.#node(child);
				});
			}

			case "Property": {
				if (!node.shorthand)
					return this.#inside(node, (child) =>
						node.computed && child === node.key ? this.#key(child) : this.#node(child));
				const value = node.value as AnyNode;
				const printed = this.#node(value);
				const name = this.#text.slice(node.key.start, node.key.end);
				return value.type === "Identifier" && printed !== name ? `${name}: ${printed}` : printed;
			}

			case "MethodDefinition": {
				return this.#inside(node, (child) =>
					node.computed && child === node.key ? this.#key(child) : this.#node(child));
			}

			case "MemberExpression": {
				return this.#inside(node, (child) =>
					node.computed && child === node.property ? this.#key(child) : this.#node(child));
			}

			case "CallExpression": {
				const call = this.#reading.calls.get(node);
				if (call?.kind === "any") return `${this.#name}.input(${call.input})`;
				if (call?.kind !== "assert" && call?.kind !== "assume") return this.#inside(node);
				const callee
					= call.kind === "assert"
						? `${this.#name}.judge(${this.#id(node)}, ${JSON.stringify(call.url)}, ${JSON.stringify(call.path)})`
						: `${this.#name}.assume`;
				return this.#inside(node, (child) => (child === node.callee ? callee : this.#node(child)));
			}

			case "BlockStatement": {
				return this.#list(node, node.body);
			}

			case "SwitchCase": {
				return this.#list(node, node.consequent);
			}

			case "IfStatement": {
				return this.#inside(node, (child) => (child === node.test ? this.#node(child) : this.#body(child)));
			}

			case "TryStatement": {
				const at = `${this.#name}$at`;
				return this.#inside(node, (child) =>
					child === node.finalizer
						? `{ const ${at} = ${this.#name}.at; ${this.#node(child)} ${this.#name}.at = ${at}; }`
						:	this.#node(child));
			}

			case "CatchClause": {
				const outer = this.#caught;
				this.#caught = node.param?.type === "Identifier" ? node.param.name : undefined;
				const printed = this.#inside(node);
				this.#caught = outer;
				return printed;
			}

			case "ThrowStatement": {
				const { argument } = node;
				if (argument.type === "Identifier" && argument.name === this.#caught) return this.#inside(node);
				return this.#inside(node, (child) => `${this.#name}.throws((${this.#node(child)}))`);
			}

			case "ForInStatement":
			case "ForOfStatement": {
				return this.#inside(node, (child) => (child === node.body ? this.#body(child) : this.#node(child)));
			}

			case "DoWhileStatement":
			case "ForStatement":
			case "WhileStatement": {
				const { body, test, update } = node as ForStatement;
				return this.#inside(node, (child) => {
					if (child === body) return this.#body(child);
					const isAgain = child === test || child === update;
					return isAgain ? `(${this.#name}.at = ${this.#id(child)}, ${this.#node(child)})` : this.#node(child);
				});
			}

			default: {
				return this.#inside(node);
			}
		}
	};

	constructor(reading: Reading, program: Program, nodes: Node[]) {
		this.#reading = reading;
		this.#program = program;
		this.#nodes = nodes;
		this.#pieces = [...reading.functions, ...reading.classes, ...reading.constants].map(({ node }) => node);
		const texts = [reading.rule, ...this.#pieces].map((node) => program.textOf(node));
		let name = "$qed";
		while (texts.some((text) => text.includes(name))) name += "$";
		this.#name = name;
	}

	#id(node: Node): number {
		this.#nodes.push(node);
		return this.#nodes.length - 1;
	}

	#inside(node: Node, print: Print = this.#node): string {
		let { start } = node;
		let printed = "";
		for (const child of childrenOf(node).toSorted((left, right) => left.start - right.start)) {
			printed += this.#text.slice(start, child.start) + print(child);
			start = child.end;
		}

		return printed + this.#text.slice(start, node.end);
	}

	#inner(node: AnyNode): string {
		return ` ${this.#name}.inner(${this.#id(node)}, () => (${this.#node(node)}))`;
	}

	#key(node: AnyNode): string {
		return `${this.#name}.key(${this.#id(node)}, (${this.#node(node)}))`;
	}

	#at(node: Node): string {
		return `${this.#name}.at = ${this.#id(node)};`;
	}

	#body(node: AnyNode): string {
		return node.type === "BlockStatement" ? this.#node(node) : `{ ${this.#at(node)} ${this.#node(node)} }`;
	}

	#list(node: Node, statements: readonly Node[], isRule = false): string {
		return this.#inside(node, (child) => {
			if (!statements.includes(child) || child.type === "FunctionDeclaration") return this.#node(child);
			const seen = isRule && child.type === "VariableDeclaration" && child.kind === "const" ? declaredIn([child]) : [];
			return [
				`;${this.#at(child)}`,
				this.#node(child),
				...seen.map(({ name }) => `;${this.#name}.see(${JSON.stringify(name)}, ${name});`),
			].join(" ");
		});
	}

	#function(node: FunctionNode): string {
		const { async, body } = node;
		const name = this.#name;
		return this.#inside(node, (child) => {
			if (child !== body) return this.#node(child);
			if (body.type !== "BlockStatement")
				return async ? ` ${name}.later(${this.#id(child)}, async () => (${this.#node(child)}))` : this.#inner(child);
			const code = this.#list(body, body.body, node === this.#reading.rule);
			return `{ ${name}.enter(${this.#id(node)}); try ${code} catch (${name}$) { ${name}.threw(${name}$); throw ${name}$; } finally { ${name}.leave(); } }`;
		});
	}

	#outside(entity: Entity): string | undefined {
		if (entity.kind === "module") return `process.getBuiltinModule(${JSON.stringify(entity.url)}).${entity.name}`;
		return "node" in entity ? `${this.#name}.outside[${this.#pieces.indexOf(entity.node)}]` : undefined;
	}

	#piece(node: Node): string {
		this.#text = this.#program.module(placeOf(node).url).text;
		return `(${this.#node(node as AnyNode)})`;
	}

	print(): { constants: string; rule: string } {
		const { rule, constants } = this.#reading;
		const pieces = this.#pieces.map((node) => `() => ${this.#piece(node)}`);
		const first = this.#pieces.length - constants.length;
		return {
			constants: `(function (${this.#name}) { "use strict"; ${this.#name}.prepare([${pieces.join(", ")}]); return [${constants.map((_, index) => `() => ${this.#name}.outside[${first + index}]`).join(", ")}]; })`,
			rule: `(function (${this.#name}) { "use strict"; return ${this.#piece(rule)}; })`,
		};
	}
}
