import {
	parse,
	type AnyNode,
	type CallExpression,
	type Expression,
	type Identifier,
	type MemberExpression,
	type MethodDefinition,
	type Node,
	type Pattern,
	type Program as Root,
	type Property,
	type SpreadElement,
	type Statement,
	type VariableDeclaration,
} from "acorn";

import { CHANGERS, CHECKS, CLASSES, EXACT, HIDDEN, isKnown, LOCAL, MATHS, MODULES, rounds } from "./builtins.ts";
import { declaredIn, isClass, isFunction, namesIn, visit, type ClassNode, type FunctionNode } from "./syntax.ts";

import type { Loaded, Place } from "./child.ts";

export type InputType = "bigint" | "boolean" | "int" | "number";
export type Input = { name: string; type: InputType };

export type Entity
	= | { kind: "api"; name: string }
		| { kind: "assert"; url: string; path: string[] }
		| { kind: "class"; node: ClassNode; name: string; url: string }
		| { kind: "constant"; node: Expression; name: string }
		| { kind: "function"; node: FunctionNode; name: string; url: string }
		| { kind: "global"; name: string }
		| { kind: "module"; url: string; name: string }
		| { kind: "namespace"; url: string }
		| { kind: "value"; value: number | undefined };

export type Call
	= | { kind: "any"; input: number }
		| { kind: "assert"; url: string; path: string[]; equality?: { isStrict: boolean; isNegated: boolean } }
		| { kind: "assume" | "function" }
		| { kind: "math"; name: string };

export type Reading = {
	rule: FunctionNode;
	inputs: Input[];
	refs: Map<Node, Entity>;
	calls: Map<Node, Call>;
	assertions: CallExpression[];
	assumptions: string[];
	functions: Extract<Entity, { kind: "function" }>[];
	classes: Extract<Entity, { kind: "class" }>[];
	constants: Extract<Entity, { kind: "constant" }>[];
	direct: { functions: number; constants: number };
	recursive: boolean;
	shared: boolean;
	followed: boolean;
	waits: boolean;
	runOnly: Unknown | undefined;
	limits: Set<string>;
	outside: Set<string>;
};

export const placeOf = (node: Node): Place => ({
	url: node.loc?.source ?? "",
	line: node.loc?.start.line ?? 0,
	column: node.loc?.start.column ?? 0,
});

export class Unknown extends Error {
	readonly place: Place | undefined;
	readonly tip: string | undefined;

	reading: Reading | undefined;

	constructor(why: string, node?: Node, tip?: string) {
		super(why);
		this.place = node && placeOf(node);
		this.tip = tip;
	}
}

const CONSTANTS: Record<string, number | undefined> = {
	undefined,
	NaN: Number.NaN,
	Infinity: Number.POSITIVE_INFINITY,
};
const INDEX = new URL("index.js", import.meta.url).href;
const ERRORS = new Set(["Error", "EvalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError"]);
const OPERATORS = new Set([
	"!=",
	"!==",
	"%",
	"&",
	"*",
	"**",
	"+",
	"-",
	"/",
	"<",
	"<<",
	"<=",
	"==",
	"===",
	">",
	">=",
	">>",
	">>>",
	"^",
	"|",
]);
const NAMES: Partial<Record<AnyNode["type"], string>> = {
	ArrayPattern: "this kind of destructuring",
	AwaitExpression: "`await`",
	ChainExpression: "`?.`",
	ClassDeclaration: "a class",
	ClassExpression: "a class",
	DoWhileStatement: "`do … while`",
	ForInStatement: "`for … in`",
	ForOfStatement: "`for … of`",
	ImportExpression: "`import()`",
	LabeledStatement: "a label",
	MemberExpression: "this property",
	NewExpression: "`new`",
	ObjectExpression: "an object",
	ObjectPattern: "this kind of destructuring",
	RestElement: "`...`",
	SpreadElement: "`...`",
	SwitchStatement: "`switch`",
	TemplateLiteral: "a string",
	ThisExpression: "`this`",
	TryStatement: "`try`",
	YieldExpression: "`yield`",
};
const INSTEAD: Record<string, string> = {
	deepEqual: "equal",
	deepStrictEqual: "strictEqual",
	equal: "equal",
	notDeepEqual: "notEqual",
	notDeepStrictEqual: "notStrictEqual",
	notEqual: "notEqual",
	notStrictEqual: "notStrictEqual",
	strictEqual: "strictEqual",
};
const EQUALITIES = new Set(["equal", "notEqual", "notStrictEqual", "strictEqual"]);
const ASSERTIONS = new Set([
	...Object.keys(INSTEAD),
	"doesNotMatch",
	"doesNotReject",
	"doesNotThrow",
	"fail",
	"ifError",
	"match",
	"partialDeepStrictEqual",
	"rejects",
	"throws",
]);
const CHANGES = "it changes every time: make it an input with `any`";

const cannotRead = (node: Node, what = NAMES[node.type as AnyNode["type"]] ?? `\`${node.type}\``): Unknown =>
	new Unknown(`can't read ${what}`, node, "keep it out of the code that the proof calls");

type Module = {
	url: string;
	text: string;
	root: Root;
	names: Map<string, (use?: Node) => Entity>;
	assigned: Set<string>;
	changes: { path: string[]; node: Node }[];
	consts: Map<string, number>;
	waits: number;
	imported: Map<string, string>;
};

type Imported = { name: string; imported: string; specifier: string; node: Node };

const importsIn = (declaration: Node): Imported[] => {
	const { type, kind, declarations } = declaration as VariableDeclaration;
	const found: Imported[] = [];
	if (type !== "VariableDeclaration" || kind !== "const") return found;
	for (const { id, init } of declarations) {
		if (init?.type !== "AwaitExpression" || init.argument.type !== "ImportExpression") continue;
		const { source } = init.argument;
		if (source.type !== "Literal") continue;
		const specifier = String(source.value);
		if (id.type === "Identifier") found.push({ name: id.name, imported: "*", specifier, node: id });
		if (id.type !== "ObjectPattern") continue;
		for (const { type: part, key, value } of id.properties as Property[])
			if (part === "Property" && key.type === "Identifier" && value.type === "Identifier")
				found.push({ name: value.name, imported: key.name, specifier, node: value });
	}

	return found;
};

const changing
	= (name: string, kind: string, node: Node) =>
		(use = node): Entity => {
			throw new Unknown(
				`\`${name}\` is a \`${kind}\`, and it can change`,
				use,
				"use a top-level `const`, or make it an input with `any`",
			);
		};

const parseModule = (text: string, url: string): Root => {
	const root = parse(text, {
		allowHashBang: true,
		ecmaVersion: "latest",
		locations: true,
		sourceFile: url,
		sourceType: "module",
		checkPrivateFields: url !== "",
	});
	visit(root, (node) => {
		if (node.type === "Literal" && typeof node.value === "number") node.value = Number(node.raw?.replaceAll("_", ""));
		return true;
	});
	return root;
};

export const pathOf = (node: Node): string[] => {
	const one = node as AnyNode;
	if (one.type === "MemberExpression") return [...pathOf(one.object), (one.property as Identifier).name];
	return [one.type === "Identifier" ? one.name : ""];
};

export const parseCode = (text: string, isMember = false): Node | undefined => {
	for (const code of isMember ? [`(class { ${text} })`] : [`(${text})`, `({${text}})`]) {
		try {
			const [statement] = parseModule(code, "").body;
			const expression = statement?.type === "ExpressionStatement" ? statement.expression : undefined;
			if (isMember) return expression?.type === "ClassExpression" ? expression.body.body[0] : undefined;
			return expression?.type === "ObjectExpression" && code.startsWith("({") ? expression.properties[0] : expression;
		} catch (error) {
			if (!(error instanceof SyntaxError)) throw error;
		}
	}

	return undefined;
};

const namesAround = (root: Node, target: Node): Set<string> => {
	const names = new Set<string>();
	const add = (body: readonly (Node | null | undefined)[]): void => {
		for (const { name } of declaredIn(body.filter((one) => one !== null && one !== undefined))) names.add(name);
	};

	visit(root, (node) => {
		if (target.start < node.start || target.end > node.end) return false;
		if (isFunction(node)) for (const name of node.params.flatMap((parameter) => namesIn(parameter))) names.add(name);
		switch (node.type) {
			case "BlockStatement": {
				add(node.body);
				break;
			}

			case "CatchClause": {
				for (const name of node.param ? namesIn(node.param) : []) names.add(name);
				break;
			}

			case "ForInStatement":
			case "ForOfStatement": {
				add([node.left]);
				break;
			}

			case "ForStatement": {
				add([node.init]);
				break;
			}

			case "SwitchStatement": {
				add(node.cases.flatMap(({ consequent }) => consequent));
				break;
			}

			default:
		}

		return true;
	});
	return names;
};

const changedBy = (node: AnyNode): Node[] => {
	const members = (targets: (Node | null | undefined)[]): Node[] =>
		targets.flatMap((target) => (target?.type === "MemberExpression" ? [target] : []));
	switch (node.type) {
		case "AssignmentExpression": {
			return members(node.left.type === "ArrayPattern" ? node.left.elements : [node.left]);
		}

		case "UnaryExpression": {
			return node.operator === "delete" ? members([node.argument]) : [];
		}

		case "UpdateExpression": {
			return members([node.argument]);
		}

		case "CallExpression": {
			const { callee, arguments: args } = node;
			if (callee.type !== "MemberExpression" || callee.property.type !== "Identifier") return [];
			const isObject = callee.object.type === "Identifier" && ["Object", "Reflect"].includes(callee.object.name);
			if (isObject) return /^(?:assign|define|set)/.test(callee.property.name) ? args.slice(0, 1) : [];
			return CHANGERS.has(callee.property.name) ? [callee.object] : [];
		}

		default: {
			return [];
		}
	}
};

const isImported = (
	name: string,
	{ computed, object, property }: MemberExpression,
	imported?: Map<string, string>,
): boolean => {
	if (computed) return false;
	const from = (property as Identifier).name;
	return imported ? from === imported.get(name) : object.type === "Identifier" && [name, "default"].includes(from);
};

const asExpression = (type: unknown): unknown =>
	type === "FunctionDeclaration" || type === "ClassDeclaration" ? type.replace("Declaration", "Expression") : type;

export const isSame = (
	one: unknown,
	other: unknown,
	imported?: Map<string, string>,
	pairs?: Map<Node, Node>,
): boolean => {
	if (Array.isArray(one))
		return (
			Array.isArray(other)
			&& one.length === other.length
			&& one.every((item, index) => isSame(item, other[index], imported, pairs))
		);
	if (typeof one !== "object" || one === null) return Object.is(one, other);
	if (typeof other !== "object" || other === null) return false;
	const [left, right] = [one, other] as [AnyNode, AnyNode];
	if (right.type === "SequenceExpression" && left.type !== "SequenceExpression") {
		const [first, second, ...rest] = right.expressions;
		const isCall = first?.type === "Literal" && first.value === 0 && second?.type === "MemberExpression";
		return isCall && rest.length === 0 && isSame(left, second, imported, pairs);
	}

	if (left.type === "Identifier" && (right.type === "MemberExpression" || imported?.get(left.name) === "*")) {
		pairs?.set(left, right);
		return right.type === "Identifier" || (right.type === "MemberExpression" && isImported(left.name, right, imported));
	}

	return Object.entries(one).every(
		([key, value]) =>
			["bigint", "end", "loc", "raw", "shorthand", "start"].includes(key)
			|| (key === "id" && value === null)
			|| isSame(
				key === "type" ? asExpression(value) : value,
				key === "type" ? asExpression(right.type) : Reflect.get(other, key),
				imported,
				pairs,
			),
	);
};

class Absent extends Unknown {}

export class Program {
	readonly #loaded: Loaded;

	readonly #modules = new Map<string, Module>();

	#proof = { url: "", at: 0 };

	constructor(loaded: Loaded) {
		this.#loaded = loaded;
	}

	#isLate(module: Module, start: number): boolean {
		const { url, at } = this.#proof;
		const seen = new Set<string>();
		const follow = (from: string): void => {
			for (const [key, to] of Object.entries(this.#loaded.links)) {
				if (!key.startsWith(`${from} `) || seen.has(to)) continue;
				seen.add(to);
				follow(to);
			}
		};

		follow(module.url);
		if (module.url !== url) return seen.has(url);
		const isLoop = seen.has(url) || (url === this.#loaded.entry && this.#loaded.isPartial);
		return start > (isLoop ? at : Math.max(at, module.waits));
	}

	#mustBeSet(module: Module, start: number, name: string, node: Node | undefined): void {
		if (this.#isLate(module, start))
			throw new Unknown(
				`\`${name}\` may have no value yet when this proof runs`,
				node,
				"move it above the test, in a file that doesn't import the test",
			);
	}

	#link(module: Module, specifier: string, node: Node): string {
		const url = this.#loaded.links[`${module.url} ${specifier}`];
		if (!url) throw new Unknown(`can't find \`${specifier}\``, node);
		return url;
	}

	#declare(module: Module): void {
		const { names, root } = module;
		visit(root, (node) => {
			if (node.type === "AssignmentExpression") for (const name of namesIn(node.left)) module.assigned.add(name);
			if (node.type === "UpdateExpression" && node.argument.type === "Identifier")
				module.assigned.add(node.argument.name);
			if (
				(node.type === "ForInStatement" || node.type === "ForOfStatement")
				&& node.left.type !== "VariableDeclaration"
			)
				for (const name of namesIn(node.left)) module.assigned.add(name);
			if (node.type === "Identifier" && node.name === "eval") module.assigned.add("eval");
			for (const target of changedBy(node)) module.changes.push({ path: pathOf(target), node });
			return true;
		});
		visit(root, (node) => {
			if (node.type === "VariableDeclaration" && node.kind === "var")
				for (const { name } of declaredIn([node])) names.set(name, changing(name, "var", node));
			return !isFunction(node);
		});
		for (const statement of root.body) {
			if (statement.type !== "ExpressionStatement" || module.url !== this.#loaded.entry) continue;
			visit(statement, (node) => {
				if (node.type === "CallExpression")
					for (const argument of node.arguments)
						if (argument.type === "Identifier") module.changes.push({ path: [argument.name], node });
				return !isFunction(node);
			});
		}

		for (const statement of root.body) {
			if (statement.type === "ImportDeclaration") {
				for (const specifier of statement.specifiers) {
					let imported = "*";
					if (specifier.type === "ImportDefaultSpecifier") imported = "default";
					else if (specifier.type === "ImportSpecifier")
						imported
							= specifier.imported.type === "Identifier" ? specifier.imported.name : String(specifier.imported.value);
					module.imported.set(specifier.local.name, imported);
					names.set(specifier.local.name, () =>
						this.exported(this.#link(module, String(statement.source.value), specifier), imported, specifier));
				}

				continue;
			}

			const declaration
				= statement.type === "ExportNamedDeclaration" || statement.type === "ExportDefaultDeclaration"
					? statement.declaration
					: statement;
			if (!declaration || (declaration.type === "FunctionDeclaration" && !declaration.id)) continue;
			for (const { name, imported, specifier, node } of importsIn(declaration)) {
				module.consts.set(name, node.start);
				names.set(name, () => this.exported(this.#link(module, specifier, node), imported, node));
			}

			for (const { name, kind, id, node, init } of declaredIn([declaration])) {
				const target = node ?? (isFunction(init) ? init : undefined);
				const code = isClass(declaration) ? declaration : init;
				if (kind === "const" || kind === "class") module.consts.set(name, id.start);
				if ((kind === "function" || kind === "class") && (module.assigned.has(name) || module.assigned.has("eval"))) {
					names.set(name, () => {
						throw new Unknown(`something in the file assigns to \`${name}\``, declaration);
					});
				} else if (isClass(code) && (kind === "class" || kind === "const")) {
					names.set(name, () => ({ kind: "class", node: code, name, url: module.url }));
				} else if (kind === "function" || (kind === "const" && target)) {
					names.set(name, () => ({
						kind: "function",
						node: target as FunctionNode,
						name,
						url: module.url,
					}));
				} else if (kind === "const" && init?.type === "Identifier") {
					names.set(name, (use) => this.lookup(module, init.name, use));
				} else if (kind === "const" && init && !names.has(name)) {
					names.set(name, () => ({ kind: "constant", node: init, name }));
				} else if (kind === "const" && !names.has(name)) {
					names.set(name, () => {
						throw cannotRead(declaration, "this kind of destructuring");
					});
				} else if (kind !== "const") {
					names.set(name, changing(name, kind, declaration));
				}
			}
		}
	}

	startAt(url: string, statement: Node): void {
		const declaration = (statement as { declaration?: Node | null }).declaration ?? statement;
		this.#proof = { url, at: declaration.type === "FunctionDeclaration" ? 0 : statement.start };
	}

	module(url: string, node?: Node): Module {
		const known = this.#modules.get(url);
		if (known) return known;
		const text = this.#loaded.files[url];
		if (text === undefined) throw new Unknown(`can't read \`${url}\`, because it isn't an ES module`, node);
		const root = parseModule(text, url);
		const module: Module = {
			url,
			text,
			root,
			names: new Map(),
			assigned: new Set(),
			changes: [],
			consts: new Map(),
			waits: Number.POSITIVE_INFINITY,
			imported: new Map(),
		};
		for (const statement of root.body)
			visit(statement, (one) => {
				const waits
					= one.type === "AwaitExpression"
						|| (one.type === "ForOfStatement" && one.await)
						|| (one.type === "VariableDeclaration" && one.kind === "await using");
				if (waits) module.waits = Math.min(module.waits, statement.start);
				return !isFunction(one);
			});
		this.#modules.set(url, module);
		this.#declare(module);
		return module;
	}

	textOf(node: Node): string {
		return this.#modules.get(placeOf(node).url)?.text.slice(node.start, node.end) ?? "";
	}

	match(node: Node, text: string): Map<Node, Node> | undefined {
		const pairs = new Map<Node, Node>();
		const full = (node as MethodDefinition).static ? `static ${text}` : text;
		if (this.textOf(node) === full) return pairs;
		return (
			isSame(node, parseCode(full, node.type === "MethodDefinition"), this.module(placeOf(node).url).imported, pairs)
		)
			? pairs
			: undefined;
	}

	lineAt({ url, line }: Place): string {
		return this.#modules.get(url)?.text.split(/\r?\n/)[line - 1]?.trim() ?? "";
	}

	lookup(module: Module, name: string, use?: Node): Entity {
		const start = module.consts.get(name);
		if (start !== undefined) this.#mustBeSet(module, start, name, use);
		return module.names.get(name)?.(use) ?? { kind: "global", name };
	}

	changeOf(node: Node): Node | undefined {
		for (const url of Object.keys(this.#loaded.files)) {
			const module = this.module(url);
			for (const { path, node: change } of module.changes) {
				const [name = "", member = ""] = path;
				if (!module.names.has(name) || namesAround(module.root, change).has(name)) continue;
				try {
					const entity = module.names.get(name)?.(change);
					const found = entity?.kind === "namespace" ? this.exported(entity.url, member, change) : entity;
					if (found && "node" in found && found.node === node) return change;
				} catch (error) {
					if (!(error instanceof Unknown)) throw error;
				}
			}
		}

		return undefined;
	}

	exported(url: string, name: string, node: Node, seen = new Set<string>()): Entity {
		if (url === INDEX) return { kind: "api", name };
		if (url === "node:assert" || url === "node:assert/strict")
			return { kind: "assert", url, path: name === "*" || name === "default" ? [] : [name] };
		if (url.startsWith("node:")) {
			if (MODULES[url] && (name === "*" || name === "default")) return { kind: "namespace", url };
			if (MODULES[url]?.includes(name)) return { kind: "module", url, name };
			throw new Unknown(`can't read \`${name === "*" || name === "default" ? url : `${name}\` from \`${url}`}\``, node);
		}

		const module = this.module(url, node);
		if (name === "*") return { kind: "namespace", url };
		const key = `${url} ${name}`;
		if (seen.has(key)) throw new Absent(`can't find \`${name}\``, node);
		seen.add(key);
		const found: Entity[] = [];
		let problem: Unknown | undefined;
		for (const statement of module.root.body) {
			if (statement.type === "ExportDefaultDeclaration" && name === "default") {
				const { declaration } = statement;
				if (declaration.type === "FunctionDeclaration" || isFunction(declaration)) {
					const id = "id" in declaration ? declaration.id : null;
					if (id && declaration.type === "FunctionDeclaration") return this.lookup(module, id.name, node);
					if (declaration.type !== "FunctionDeclaration") this.#mustBeSet(module, declaration.start, "default", node);
					return { kind: "function", node: declaration, name: "", url };
				}

				this.#mustBeSet(module, declaration.start, "default", node);
				if (isClass(declaration)) return { kind: "class", node: declaration, name: "", url };
				return declaration.type === "Identifier"
					? this.lookup(module, declaration.name, node)
					: { kind: "constant", node: declaration as Expression, name: "" };
			}

			if (statement.type === "ExportNamedDeclaration") {
				if (statement.declaration && declaredIn([statement.declaration]).some((one) => one.name === name))
					return this.lookup(module, name, node);
				for (const specifier of statement.specifiers) {
					const exported
						= specifier.exported.type === "Identifier" ? specifier.exported.name : String(specifier.exported.value);
					if (exported !== name) continue;
					const local = specifier.local.type === "Identifier" ? specifier.local.name : String(specifier.local.value);
					return statement.source
						? this.exported(this.#link(module, String(statement.source.value), node), local, node, seen)
						: this.lookup(module, local, node);
				}
			} else if (statement.type === "ExportAllDeclaration") {
				const target = this.#link(module, String(statement.source.value), node);
				const as
					= statement.exported
						&& (statement.exported.type === "Identifier" ? statement.exported.name : String(statement.exported.value));
				if (as === name) return this.exported(target, "*", node, seen);
				if (!as && name !== "default") {
					try {
						found.push(this.exported(target, name, node, seen));
					} catch (error) {
						if (!(error instanceof Unknown)) throw error;
						if (!(error instanceof Absent)) problem ??= error;
					}
				}
			}
		}

		if (problem) throw problem;
		const [only] = found;
		if (only && found.length === 1) return only;
		throw new Absent(`can't find where \`${name}\` comes from`, node);
	}
}

type Found = { rule: FunctionNode; code: string; outer: Set<string>; statement: Node };

const ruleOf = (program: Program, module: Module, call: CallExpression, statement: Node): Found => {
	const [argument] = call.arguments;
	const inline = new Unknown(
		"can't find the rule of this proof",
		call,
		"write it inside the call, as in `proof(() => { … })`",
	);
	if (!argument || call.arguments.length !== 1) throw inline;
	const outer = new Set<string>();
	visit(statement, (node) => {
		if (node === argument) return false;
		if (isFunction(node)) for (const name of node.params.flatMap((parameter) => namesIn(parameter))) outer.add(name);
		if (
			node === statement
			|| (statement.type === "ExportNamedDeclaration" && node === (statement as { declaration?: Node }).declaration)
		)
			return true;
		if (isFunction(node) && "id" in node && node.id) outer.add(node.id.name);
		if (node.type === "VariableDeclaration" || node.type === "FunctionDeclaration" || node.type === "ClassDeclaration")
			for (const { name } of declaredIn([node])) outer.add(name);
		if (node.type === "ClassExpression" && node.id) outer.add(node.id.name);
		if (node.type === "CatchClause" && node.param) for (const name of namesIn(node.param)) outer.add(name);
		return true;
	});
	if (isFunction(argument)) {
		const { line, column } = placeOf(argument);
		const code = `(${"\n".repeat(line - 1)}${" ".repeat(line > 1 ? column : column - 1)}${program.textOf(argument)})`;
		return { rule: argument, code, outer, statement };
	}

	if (argument.type !== "Identifier" || outer.has(argument.name)) throw inline;
	program.startAt(module.url, statement);
	const entity = program.lookup(module, argument.name);
	if (entity.kind !== "function" || entity.url !== module.url) throw inline;
	return { rule: entity.node, code: entity.name, outer: new Set(), statement };
};

export const findRule = (
	program: Program,
	place: Place,
	text: string,
): Omit<Found, "statement"> => {
	const module = program.module(place.url);
	const isOwn = module.text.includes(text);
	const found: Found[] = [];
	let hidden = 0;
	let problem: Unknown | undefined;
	const tried = <T>(read: () => T): T | undefined => {
		try {
			return read();
		} catch (error) {
			if (!(error instanceof Unknown)) throw error;
			if (!problem || error.place?.line === place.line) problem = error;
			return undefined;
		}
	};

	const isProof = (name: string): boolean => {
		const before = problem;
		const entity = tried(() => program.lookup(module, name));
		problem = before;
		return entity?.kind === "api" && ["*", "proof"].includes(entity.name);
	};

	for (const statement of module.root.body) {
		if (statement.type === "ImportDeclaration") continue;
		visit(statement, (node) => {
			if (!isOwn && node.type === "Identifier" && isProof(node.name)) hidden += 1;
			if (node.type !== "CallExpression" || node.callee.type === "CallExpression") return true;
			const { line, column } = placeOf(node.callee.type === "MemberExpression" ? node.callee.property : node.callee);
			const isHere
				= isOwn
					? line === place.line && column === place.column
					: node.callee.type === "Identifier" && isProof(node.callee.name);
			const one = isHere ? tried(() => ruleOf(program, module, node, statement)) : undefined;
			if (one) found.push(one);
			if (one) hidden -= 1;
			return true;
		});
	}

	let same: Found[] = [];
	if (isOwn) {
		same = found.filter(({ rule }) => program.textOf(rule) === text);
	} else if (hidden === 0) {
		same = found.filter(({ rule }) => program.match(rule, text));
	}

	const [first] = same;
	if (!first || same.some(({ rule }) => program.textOf(rule) !== program.textOf(first.rule)))
		throw (
			problem
			?? new Unknown(
				"the rule that runs isn't the one in the file",
				undefined,
				"write it inside the call, as in `proof(() => { … })`",
			)
		);
	program.startAt(module.url, first.statement);
	return { rule: first.rule, code: first.code, outer: new Set(same.flatMap(({ outer }) => [...outer])) };
};

type Local = { kind: string; owner: Node; target?: FunctionNode | undefined };
type Scope = { names: Map<string, Local>; parent: Scope | undefined };

export class Reader {
	readonly #program: Program;

	readonly #outer: Set<string>;

	readonly #edges = new Map<Node, Set<FunctionNode>>();

	readonly #bound = new Set<Node>();

	#module: Module;

	#current: Node;

	#inLoop = false;

	#unknownCallee = false;

	readonly reading: Reading;

	constructor(program: Program, rule: FunctionNode, outer: Set<string>) {
		this.#program = program;
		this.#outer = outer;
		this.#module = program.module(placeOf(rule).url);
		this.#current = rule;
		this.reading = {
			rule,
			inputs: [],
			refs: new Map(),
			calls: new Map(),
			assertions: [],
			assumptions: [],
			functions: [],
			classes: [],
			constants: [],
			direct: { functions: 0, constants: 0 },
			recursive: false,
			shared: false,
			followed: false,
			waits: false,
			runOnly: undefined,
			limits: new Set(),
			outside: new Set(),
		};
		if (rule.params.length > 0)
			throw new Unknown("a rule takes no parameters", rule, "get the inputs with `any`, as in `const n = any(int);`");
		try {
			this.#function(rule, undefined);
		} catch (error) {
			if (error instanceof Unknown) error.reading = this.reading;
			throw error;
		}

		this.reading.recursive = this.#unknownCallee || this.#hasCycle();
		const { assertions, constants, followed, functions, limits, outside, runOnly, shared } = this.reading;
		const own = [...assertions];
		const direct = { functions: functions.length, constants: constants.length };
		this.reading.limits = outside;
		for (const { node } of constants) {
			this.#module = program.module(placeOf(node).url);
			this.#expression(node, undefined);
		}

		Object.assign(this.reading, { assertions: own, direct, followed, limits: limits.union(outside), runOnly, shared });
	}

	#hasCycle(): boolean {
		const done = new Set<Node>();
		const active = new Set<Node>();
		const enter = (node: Node): boolean => {
			if (active.has(node)) return true;
			if (done.has(node)) return false;
			active.add(node);
			const cycle = [...(this.#edges.get(node) ?? [])].some((next) => enter(next));
			active.delete(node);
			done.add(node);
			return cycle;
		};

		return enter(this.reading.rule);
	}

	#function(node: FunctionNode, parent: Scope | undefined): void {
		if (node.async || node.generator) this.#run(node, node.async ? "an `async` function" : "a generator");
		this.reading.waits ||= node.async;
		const outer = { current: this.#current, inLoop: this.#inLoop };
		this.#current = node;
		this.#inLoop = false;
		if (!this.#edges.has(node)) this.#edges.set(node, new Set());
		const scope: Scope = { names: new Map(), parent };
		if (node.type === "FunctionExpression" && node.id)
			scope.names.set(node.id.name, { kind: "function", owner: node, target: node });
		const inner: Scope = { names: new Map(), parent: scope };
		for (const name of node.params.flatMap((parameter) => namesIn(parameter)))
			inner.names.set(name, { kind: "let", owner: node });
		visit(node.body, (one) => {
			if (one.type === "VariableDeclaration" && one.kind === "var")
				for (const { name } of declaredIn([one])) inner.names.set(name, { kind: "var", owner: node });
			return !isFunction(one);
		});
		for (const parameter of node.params) {
			this.#target(parameter, inner);
		}

		if (node.body.type === "BlockStatement") this.#block(node.body.body, inner, node === this.reading.rule);
		else this.#expression(node.body, inner);
		this.#current = outer.current;
		this.#inLoop = outer.inLoop;
	}

	#class(node: ClassNode, parent: Scope | undefined): void {
		this.#run(node);
		const scope: Scope = { names: new Map(), parent };
		if (node.id) scope.names.set(node.id.name, { kind: "class", owner: this.#current });
		if (node.superClass && !["Identifier", "MemberExpression"].includes(node.superClass.type))
			throw cannotRead(node.superClass, "a class that extends the result of a call");
		if (node.superClass && this.#builtIn(node.superClass, scope) === "Date")
			throw cannotRead(node.superClass, "a class that extends `Date`");
		for (const member of node.body.body) {
			if (member.type === "StaticBlock") throw cannotRead(member, "a `static` block");
			if (member.type === "PropertyDefinition" && member.static && member.key.type === "PrivateIdentifier")
				throw cannotRead(member, "a private `static` field");
			if (member.computed) this.#expression(member.key as Expression, scope);
			if (member.value) this.#expression(member.value, scope);
		}
	}

	#block(body: Statement[], parent: Scope, top = false): Scope {
		const scope: Scope = { names: new Map(), parent };
		for (const { name, kind, node, init } of declaredIn(body))
			scope.names.set(name, {
				kind,
				owner: this.#current,
				target: node ?? (kind === "const" && isFunction(init) ? init : undefined),
			});
		for (const statement of body) {
			if (top && statement.type === "VariableDeclaration" && this.#inputs(statement, scope)) continue;
			this.#statement(statement, scope);
		}

		return scope;
	}

	#inputs(statement: VariableDeclaration, scope: Scope): boolean {
		const isAny = (node: Expression | null | undefined): node is CallExpression =>
			node?.type === "CallExpression" && node.callee.type === "Identifier" && this.#api(node.callee, scope) === "any";
		if (statement.declarations.every(({ init }) => !isAny(init))) return false;
		for (const { id, init } of statement.declarations) {
			const [argument] = isAny(init) ? init.arguments : [];
			const type = argument && this.#api(argument, scope);
			if (
				statement.kind === "var"
				|| id.type !== "Identifier"
				|| !isAny(init)
				|| init.arguments.length !== 1
				|| !type
				|| !["bigint", "boolean", "int", "number"].includes(type)
			) {
				throw new Unknown(
					"can't read this input",
					statement,
					"write it as `const n = any(int);`, with `int`, `number`, `bigint` or `boolean`",
				);
			}

			this.reading.calls.set(init, { kind: "any", input: this.reading.inputs.length });
			this.reading.inputs.push({ name: id.name, type: type as InputType });
		}

		return true;
	}

	#api(node: Node, scope: Scope): string | undefined {
		const { type, name } = node as Identifier;
		if (type !== "Identifier" || this.#outer.has(name) || this.#find(name, scope) || !this.#module.names.has(name))
			return undefined;
		const entity = this.#program.lookup(this.#module, name);
		return entity.kind === "api" ? entity.name : undefined;
	}

	#loop(read: () => void): void {
		const outer = this.#inLoop;
		this.#inLoop = true;
		read();
		this.#inLoop = outer;
	}

	#statement(node: Statement, scope: Scope): void {
		switch (node.type) {
			case "BlockStatement": {
				this.#block(node.body, scope);
				break;
			}

			case "BreakStatement":
			case "ContinueStatement":
			case "EmptyStatement": {
				break;
			}

			case "ExpressionStatement": {
				if (!node.directive) this.#expression(node.expression, scope);
				break;
			}

			case "FunctionDeclaration": {
				if (this.#inLoop) this.#run(node, "a function made inside a loop");
				this.#edges.get(this.#current)?.add(node);
				this.#function(node, scope);
				break;
			}

			case "ClassDeclaration": {
				this.#class(node, scope);
				break;
			}

			case "IfStatement": {
				this.#expression(node.test, scope);
				this.#block([node.consequent], scope);
				if (node.alternate) this.#block([node.alternate], scope);
				break;
			}

			case "ReturnStatement": {
				if (node.argument) this.#expression(node.argument, scope);
				break;
			}

			case "ThrowStatement": {
				this.#message(node.argument, scope);
				break;
			}

			case "TryStatement": {
				if (node.finalizer) this.#run(node.finalizer, "`finally`");
				if (node.handler?.param && node.handler.param.type !== "Identifier") this.#run(node.handler.param);
				this.#block(node.block.body, scope);
				if (node.handler) {
					const inner: Scope = { names: new Map(), parent: scope };
					const { param, body } = node.handler;
					for (const name of param ? namesIn(param) : []) inner.names.set(name, { kind: "let", owner: this.#current });
					if (param) this.#target(param, inner);
					this.#block(body.body, inner);
				}

				if (node.finalizer) this.#block(node.finalizer.body, scope);
				break;
			}

			case "SwitchStatement": {
				const code = node.cases.flatMap(({ consequent }) => consequent).find((one) => isClass(one) || isFunction(one));
				if (code) this.#run(code, "a function or a class in a `switch`");
				this.#expression(node.discriminant, scope);
				const inner = this.#block(
					node.cases.flatMap(({ consequent }) => consequent),
					scope,
				);
				for (const { test } of node.cases) if (test) this.#expression(test, inner);
				break;
			}

			case "LabeledStatement": {
				this.#run(node);
				this.#statement(node.body, scope);
				break;
			}

			case "VariableDeclaration": {
				this.#variables(node, scope);
				break;
			}

			case "DoWhileStatement":
			case "WhileStatement": {
				this.#loop(() => {
					this.#expression(node.test, scope);
					this.#block([node.body], scope);
				});
				break;
			}

			case "ForStatement": {
				const inner: Scope = { names: new Map(), parent: scope };
				this.#loop(() => {
					if (node.init?.type === "VariableDeclaration") {
						for (const { name, kind } of declaredIn([node.init])) inner.names.set(name, { kind, owner: this.#current });
						this.#variables(node.init, inner);
					} else if (node.init) {
						this.#expression(node.init, inner);
					}

					if (node.test) this.#expression(node.test, inner);
					if (node.update) this.#expression(node.update, inner);
					this.#block([node.body], inner);
				});
				break;
			}

			case "ForInStatement":
			case "ForOfStatement": {
				this.#run(node);
				this.#expression(node.right, scope);
				const { left, body } = node;
				const inner: Scope = { names: new Map(), parent: scope };
				if (left.type === "VariableDeclaration")
					for (const { name, kind } of declaredIn([left])) inner.names.set(name, { kind, owner: this.#current });
				this.#loop(() => {
					if (left.type === "VariableDeclaration") this.#variables(left, inner);
					else this.#target(left, inner, node);
					this.#block([body], inner);
				});
				break;
			}

			default: {
				throw cannotRead(node);
			}
		}
	}

	#variables(node: VariableDeclaration, scope: Scope): void {
		if (node.kind === "var") this.#run(node, "`var`");
		else if (node.kind !== "const" && node.kind !== "let") throw cannotRead(node, `\`${node.kind}\``);
		for (const { id, init } of node.declarations) {
			this.#target(id, scope);
			if (node.kind === "const" && isFunction(init)) this.#bound.add(init);
			if (init) this.#expression(init, scope);
		}
	}

	#run(
		node: Node,
		what?: string,
		tip = "`assume` a smaller range: with at most 100,000 combinations, every one is run, and this works",
	): void {
		const { message } = cannotRead(node, what);
		this.reading.runOnly ??= new Unknown(`${message} with so many inputs`, node, tip);
		this.reading.shared = true;
	}

	#note(name: string): void {
		const [owner, method = ""] = name.split(".", 2);
		this.reading.waits ||= owner === "Promise";
		if (owner === "Math" && !EXACT.has(method)) this.reading.limits.add(rounds(name));
		if (owner === "Date" || method.startsWith("toLocale") || method === "localeCompare") this.reading.limits.add(LOCAL);
	}

	#target(pattern: Pattern, scope: Scope | undefined, assigns?: Node): void {
		switch (pattern.type) {
			case "Identifier": {
				if (assigns) this.#assignable(pattern.name, assigns, scope);
				break;
			}

			case "ArrayPattern": {
				for (const element of pattern.elements) if (element) this.#target(element, scope, assigns);
				break;
			}

			case "ObjectPattern": {
				for (const property of pattern.properties) {
					if (property.type === "Property") this.#key(property, scope);
					this.#target(property.type === "Property" ? property.value : property, scope, assigns);
				}

				break;
			}

			case "AssignmentPattern": {
				this.#target(pattern.left, scope, assigns);
				this.#expression(pattern.right, scope);
				break;
			}

			case "RestElement": {
				this.#run(pattern);
				this.#target(pattern.argument, scope, assigns);
				break;
			}

			case "MemberExpression": {
				if (!this.#isValue(pattern, scope)) throw cannotRead(pattern, "a change to something outside");
				this.#run(pattern, "a change to an object or an array");
				this.#expression(pattern, scope);
				break;
			}

			default: {
				throw cannotRead(pattern);
			}
		}
	}

	#key({ computed, key }: { computed: boolean; key: Node }, scope: Scope | undefined): void {
		if (computed) {
			this.#run(key, "`[…]`");
			this.#expression(key as Expression, scope);
			return;
		}

		const { name, value } = key as { name?: string; value?: unknown };
		const text = name ?? String(value);
		if (key.type !== "PrivateIdentifier" && HIDDEN.has(text)) throw cannotRead(key, `\`.${text}\``);
		if (text === "toString" || text === "valueOf") this.#run(key, `\`${text}\``);
		this.#note(`.${text}`);
	}

	#isValue({ object }: MemberExpression, scope: Scope | undefined): boolean {
		if (object.type !== "Identifier" || this.#find(object.name, scope)) return true;
		return ["class", "constant"].includes(this.#entity(object.name, object).kind);
	}

	#isKnown(node: Node, scope: Scope | undefined): boolean {
		const { type, name } = node as Identifier;
		if (type !== "Identifier") return isFunction(node) || this.reading.refs.has(node);
		const local = this.#find(name, scope);
		return local ? local.target !== undefined : this.#entity(name, node).kind === "function";
	}

	#message(node: Expression | SpreadElement, scope: Scope | undefined): void {
		if (node.type === "Literal" && typeof node.value === "string") return;
		if (node.type === "TemplateLiteral") {
			for (const expression of node.expressions) this.#expression(expression, scope);
			return;
		}

		if (
			node.type === "NewExpression"
			&& node.callee.type === "Identifier"
			&& ERRORS.has(node.callee.name)
			&& node.arguments.length < 2
			&& this.#find(node.callee.name, scope) === undefined
			&& this.#entity(node.callee.name, node).kind === "global"
		) {
			for (const argument of node.arguments) this.#message(argument, scope);
			return;
		}

		this.#expression(node, scope);
	}

	#find(name: string, scope: Scope | undefined): Local | undefined {
		for (let current = scope; current; current = current.parent) {
			const found = current.names.get(name);
			if (found) return found;
		}

		return undefined;
	}

	#entity(name: string, node: Node): Entity {
		if (
			this.#outer.has(name)
			&& this.#module.url === placeOf(this.reading.rule).url
			&& node.start >= this.reading.rule.start
			&& node.end <= this.reading.rule.end
		) {
			throw new Unknown(
				`\`${name}\` comes from the code around the proof, and it can change`,
				node,
				"use a top-level `const`, or make it an input with `any`",
			);
		}

		return this.#program.lookup(this.#module, name, node);
	}

	#reference(node: Node, entity: Entity): void {
		const { refs, functions, classes, constants } = this.reading;
		if (entity.kind === "global") {
			const { name } = entity;
			if (isKnown(name) || (CLASSES.has(name) && name !== "Date" && name !== "Object")) {
				this.#run(node, `\`${name}\``);
				this.#note(name);
				refs.set(node, entity);
				return;
			}

			if (!Object.hasOwn(CONSTANTS, name))
				throw new Unknown(
					`can't read \`${name}\``,
					node,
					["Date", "Math"].includes(name)
						? undefined
						: (
							"only imports, functions, classes, top-level `const`s and built-ins that always give the same result can come from outside"
						),
				);
			refs.set(node, { kind: "value", value: CONSTANTS[name] });
			return;
		}

		if (entity.kind === "api" || entity.kind === "assert" || entity.kind === "namespace")
			throw new Unknown(`can't read \`${this.#program.textOf(node)}\` here`, node, "call it directly");
		if (entity.kind === "function" && entity.node === this.reading.rule)
			throw new Unknown("can't read a rule that calls itself", node);
		refs.set(node, entity);
		if (entity.kind === "module") this.#run(node, `\`${entity.name}\``);
		if (entity.kind === "module" || entity.kind === "value") return;
		if (entity.kind === "constant") {
			if (constants.every((one) => one.node !== entity.node)) constants.push(entity);
			return;
		}

		const outer = { module: this.#module, current: this.#current, inLoop: this.#inLoop };
		if (entity.kind === "function") {
			if (!this.#bound.has(node)) this.reading.followed = true;
			this.#edges.get(this.#current)?.add(entity.node);
		}

		if (this.#edges.has(entity.node)) return;
		this.#module = this.#program.module(placeOf(entity.node).url);
		if (entity.kind === "function") {
			functions.push(entity);
			this.#function(entity.node, undefined);
		} else {
			classes.push(entity);
			this.#edges.set(entity.node, new Set());
			this.#class(entity.node, undefined);
		}

		this.#module = outer.module;
		this.#current = outer.current;
		this.#inLoop = outer.inLoop;
	}

	#expression(node: Expression | SpreadElement, scope: Scope | undefined): void {
		switch (node.type) {
			case "Identifier": {
				const local = this.#find(node.name, scope);
				if (local?.target) this.#edges.get(this.#current)?.add(local.target);
				if (local?.target && !this.#bound.has(node)) this.reading.followed = true;
				if (!local) this.#reference(node, this.#entity(node.name, node));
				break;
			}

			case "Literal": {
				if (node.regex) this.#run(node, "a regular expression");
				break;
			}

			case "ThisExpression": {
				this.#mustOwnThis(node);
				this.#run(node);
				break;
			}

			case "AwaitExpression":
			case "YieldExpression": {
				if (!scope) throw cannotRead(node);
				this.#run(node);
				if (node.argument) this.#expression(node.argument, scope);
				break;
			}

			case "UnaryExpression": {
				if (!["!", "+", "-", "typeof", "~"].includes(node.operator)) this.#run(node, `\`${node.operator}\``);
				if (node.operator === "delete" && node.argument.type === "MemberExpression")
					this.#target(node.argument, scope, node);
				else this.#expression(node.argument, scope);
				break;
			}

			case "BinaryExpression": {
				if (!OPERATORS.has(node.operator)) this.#run(node, `\`${node.operator}\``);
				if (node.left.type !== "PrivateIdentifier") this.#expression(node.left, scope);
				if (node.operator === "instanceof") this.#builtIn(node.right, scope);
				else this.#expression(node.right, scope);
				if (node.operator === "**") this.#power(node.right);
				break;
			}

			case "LogicalExpression": {
				this.#expression(node.left, scope);
				this.#expression(node.right, scope);
				break;
			}

			case "ConditionalExpression": {
				this.#expression(node.test, scope);
				this.#expression(node.consequent, scope);
				this.#expression(node.alternate, scope);
				break;
			}

			case "SequenceExpression": {
				for (const expression of node.expressions) this.#expression(expression, scope);
				break;
			}

			case "ArrayExpression": {
				for (const element of node.elements) {
					if (element) this.#expression(element, scope);
					else this.#run(node, "an array with holes");
				}

				break;
			}

			case "ObjectExpression": {
				for (const property of node.properties) {
					if (property.type === "Property") this.#key(property, scope);
					if (property.type === "Property" && property.kind !== "init") this.#run(property, "a getter or a setter");
					this.#expression(property.type === "Property" ? property.value : property.argument, scope);
				}

				break;
			}

			case "AssignmentExpression": {
				this.#target(node.left, scope, node);
				this.#expression(node.right, scope);
				if (node.operator === "**=") this.#power(node.right);
				break;
			}

			case "UpdateExpression": {
				this.#target(node.argument as Pattern, scope, node);
				break;
			}

			case "ArrowFunctionExpression":
			case "FunctionExpression": {
				if (this.#inLoop) this.#run(node, "a function made inside a loop");
				if (!this.#bound.has(node)) this.reading.followed = true;
				this.#edges.get(this.#current)?.add(node);
				this.#function(node, scope);
				break;
			}

			case "ClassExpression": {
				this.#class(node, scope);
				break;
			}

			case "ChainExpression": {
				this.#run(node);
				this.#expression(node.expression, scope);
				break;
			}

			case "MemberExpression": {
				if (!this.#isValue(node, scope)) {
					this.#reference(node, this.#member(node));
					break;
				}

				const { name } = node.property as Identifier;
				if (node.computed) this.#run(node, "an element of a string or an array");
				if (name === "length") this.#run(node, "a string or an array");
				if (node.object.type !== "Super") this.#expression(node.object, scope);
				this.#key({ computed: node.computed, key: node.property }, scope);
				break;
			}

			case "TaggedTemplateExpression": {
				this.#expression(node.tag, scope);
				this.#expression(node.quasi, scope);
				break;
			}

			case "TemplateLiteral": {
				this.#run(node);
				for (const expression of node.expressions) this.#expression(expression, scope);
				break;
			}

			case "SpreadElement": {
				this.#run(node);
				this.#expression(node.argument, scope);
				break;
			}

			case "NewExpression": {
				this.#run(node);
				const isDate = this.#builtIn(node.callee, scope) === "Date";
				if (isDate && (node.arguments[0]?.type ?? "SpreadElement") === "SpreadElement")
					throw new Unknown("can't read `new Date()` without a date", node, CHANGES);
				for (const argument of node.arguments) this.#expression(argument, scope);
				break;
			}

			case "CallExpression": {
				this.#call(node, scope);
				break;
			}

			default: {
				throw cannotRead(node);
			}
		}
	}

	#mustOwnThis(node: Node): void {
		const { rule } = this.reading;
		let isOwn = this.#module.url !== placeOf(rule).url || node.start < rule.start || node.end > rule.end;
		visit(rule, (one) => {
			if (one.start > node.start || one.end < node.end) return false;
			isOwn ||= isClass(one) || (isFunction(one) && one.type !== "ArrowFunctionExpression");
			return !isOwn;
		});
		if (!isOwn) throw cannotRead(node, "`this` from the code around the proof");
	}

	#builtIn(node: Expression, scope: Scope | undefined): string | undefined {
		const entity
			= node.type === "Identifier" && !this.#find(node.name, scope) ? this.#entity(node.name, node) : undefined;
		if (entity?.kind !== "global" || !CLASSES.has(entity.name)) {
			this.#expression(node, scope);
			return undefined;
		}

		this.#note(entity.name);
		return entity.name;
	}

	#power(exponent: Expression): void {
		if (!(exponent.type === "Literal" && typeof exponent.value === "bigint")) this.reading.limits.add(rounds("**"));
	}

	#assignable(name: string, node: Node, scope: Scope | undefined): void {
		const local = this.#find(name, scope);
		if (local && local.owner !== this.#current) this.reading.shared = true;
		if (local?.kind === "let" || local?.kind === "var") return;
		throw new Unknown(
			local ? `assigns to \`${name}\`, which isn't a \`let\`` : `assigns to \`${name}\`, which is outside the function`,
			node,
		);
	}

	#member(node: MemberExpression): Entity {
		const owner = this.#entity((node.object as Identifier).name, node);
		if (node.computed || node.optional || node.property.type !== "Identifier")
			throw cannotRead(node, `this part of \`${(node.object as Identifier).name}\``);
		const { name } = node.property;
		if (owner.kind === "namespace") return this.#program.exported(owner.url, name, node);
		if (owner.kind === "assert") return { ...owner, path: [...owner.path, name] };
		if (owner.kind !== "global") throw cannotRead(node, `\`.${name}\``);
		const whole = `${owner.name}.${name}`;
		if (isKnown(whole)) return { kind: "global", name: whole };
		if (owner.name === "Math" || owner.name === "Number") {
			const own = Object.getOwnPropertyDescriptor(owner.name === "Math" ? Math : Number, name);
			if (typeof own?.value === "number" && !own.writable) return { kind: "value", value: own.value };
		}

		throw new Unknown(
			`can't read \`${whole}\``,
			node,
			["Date.now", "Math.random"].includes(whole) ? CHANGES : undefined,
		);
	}

	#call(node: CallExpression, scope: Scope | undefined): void {
		const { calls } = this.reading;
		const { callee } = node;
		if (node.optional) this.#run(node, "`?.`");
		if (callee.type === "Super" || (callee.type === "MemberExpression" && this.#isValue(callee, scope))) {
			const what = callee.type === "Super" ? "super" : `.${(callee.property as Identifier).name}`;
			this.#run(node, `\`${what}\``);
			if (callee.type !== "Super") this.#expression(callee, scope);
			for (const argument of node.arguments) this.#expression(argument, scope);
			return;
		}

		let entity: Entity | undefined;

		if (callee.type === "MemberExpression") entity = this.#member(callee);
		if (callee.type === "Identifier" && !this.#find(callee.name, scope)) entity = this.#entity(callee.name, callee);

		if (entity?.kind === "assert") {
			this.#assertion(node, entity, scope);
			return;
		}

		if (entity?.kind === "api") {
			if (entity.name === "any")
				throw new Unknown(
					"can't read `any` here",
					node,
					"give it its own line, directly in the proof: `const n = any(int);`",
				);
			if (entity.name !== "assume") throw new Unknown(`can't read \`${entity.name}\` here`, node);
			const [condition] = node.arguments;
			if (condition?.type === "SpreadElement" || node.arguments.length !== 1)
				throw new Unknown("`assume` takes one condition", node);
			this.#expression(condition!, scope);
			calls.set(node, { kind: "assume" });
			this.reading.assumptions.push(this.#program.textOf(condition!));
			return;
		}

		for (const argument of node.arguments) this.#expression(argument, scope);
		if (entity?.kind === "global" && /^(?:Math|Number)\./.test(entity.name)) {
			const [owner, name = ""] = entity.name.split(".", 2);
			calls.set(node, { kind: "math", name: entity.name });
			if (!(owner === "Math" ? MATHS : CHECKS).has(name)) this.#run(node, `\`${entity.name}\``);
			this.#note(entity.name);
			return;
		}

		calls.set(node, { kind: "function" });
		this.#bound.add(callee);
		if (callee.type === "MemberExpression") {
			this.#reference(callee, entity as Entity);
			return;
		}

		if (entity?.kind === "global" && entity.name === "Object") this.#run(node, "`Object`");
		else this.#expression(callee, scope);
		if (!this.#isKnown(callee, scope)) this.#unknownCallee = true;
	}

	#assertion(node: CallExpression, { url, path }: Extract<Entity, { kind: "assert" }>, scope: Scope | undefined): void {
		const [condition, message] = node.arguments;
		const method = path.findLast((name) => name !== "strict") ?? "ok";
		this.reading.calls.set(node, { kind: "assert", url, path });
		this.reading.assertions.push(node);
		if (node.callee.start !== node.start) throw new Unknown("can't read parentheses around `assert.ok`", node);
		const [left, right, note] = node.arguments;
		if (
			EQUALITIES.has(method)
			&& left
			&& right
			&& node.arguments.length < 4
			&& node.arguments.every(({ type }) => type !== "SpreadElement")
		) {
			const isStrict = [url, ...path].some((name) => /strict/i.test(name));
			const equality = { isStrict, isNegated: method.startsWith("not") };
			this.reading.calls.set(node, { kind: "assert", url, path, equality });
			this.#expression(left, scope);
			this.#expression(right, scope);
			if (note) this.#message(note, scope);
			return;
		}

		if (method !== "ok") {
			if (!ASSERTIONS.has(method)) throw cannotRead(node, `\`assert.${method}\``);
			this.reading.waits ||= method === "rejects" || method === "doesNotReject";
			const instead = INSTEAD[method];
			const sides = node.arguments.slice(0, 2).map((argument) => this.#program.textOf(argument));
			this.#run(
				node,
				`\`assert.${method}\``,
				instead && sides.length === 2
					? `write \`assert.${instead}(${sides.join(", ")})\`${instead === method ? "" : ", or compare field by field if they're objects"}`
					: "write it as `assert.ok(condition)`",
			);
			for (const argument of node.arguments) this.#expression(argument, scope);
			return;
		}

		if (!condition || condition.type === "SpreadElement" || node.arguments.length > 2)
			throw new Unknown("an assertion takes a condition and a message", node);
		this.#expression(condition, scope);
		if (message) this.#message(message, scope);
	}
}
