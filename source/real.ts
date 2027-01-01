import { Session, type Runtime } from "node:inspector";

import { textOf } from "./builtins.ts";
import { partsOf, type Seen, type Texts } from "./outside.ts";
import { isSame, parseCode, pathOf, placeOf, Unknown, type Entity, type Program, type Reading } from "./reader.ts";
import { isClass, isFunction, type ClassNode } from "./syntax.ts";

import type { AnyNode, CallExpression, MemberExpression, MethodDefinition, Node, Position } from "acorn";

export type Outside = { entity: Extract<Entity, { node: Node }>; value: unknown };

const HELD = "@iamnapo/qed held";
const HELD_AS = `globalThis[Symbol.for(${JSON.stringify(HELD)})]`;

const hold = (value: unknown): void => {
	Reflect.set(globalThis, Symbol.for(HELD), value);
};

const ask = <T>(session: Session, method: string, parameters: object): T => {
	let answer: unknown;
	session.post(method, parameters, (error, result) => {
		if (error) throw error;
		answer = result;
	});
	return answer as T;
};

const hiddenIn = (session: Session, code: unknown, name: string): Runtime.RemoteObject | undefined => {
	hold(code);
	try {
		const { result } = ask<Runtime.EvaluateReturnType>(session, "Runtime.evaluate", { expression: HELD_AS });
		const { internalProperties } = ask<Runtime.GetPropertiesReturnType>(session, "Runtime.getProperties", {
			objectId: result.objectId,
			ownProperties: true,
		});
		return internalProperties?.find((one) => one.name === name)?.value;
	} finally {
		Reflect.deleteProperty(globalThis, Symbol.for(HELD));
	}
};

const scopesOf = (session: Session, code: unknown): object[] => {
	try {
		const scopes = hiddenIn(session, code, "[[Scopes]]")?.objectId;
		ask(session, "Runtime.callFunctionOn", {
			objectId: scopes,
			functionDeclaration: `function () { ${HELD_AS} = Array.from(this).filter((one) => one.description !== "Global").map((one) => one.object); }`,
		});
		return Reflect.get(globalThis, Symbol.for(HELD)) as object[];
	} finally {
		Reflect.deleteProperty(globalThis, Symbol.for(HELD));
	}
};

const keyOf = ({ computed, key }: { computed: boolean; key: Node }, program: Program): string => {
	if (computed) return `Symbol(${program.textOf(key)})`;
	const { name, value } = key as { name?: string; value?: unknown };
	return name ?? String(value);
};

type Code = { path: string[]; node: Node };

export const codesIn = (
	program: Program,
	refs: Reading["refs"],
	node: AnyNode | null | undefined,
	path: string[] = [],
): Code[] => {
	const entity = node ? refs.get(node) : undefined;
	if (entity?.kind === "function") return [{ path, node: entity.node }];
	if (entity?.kind === "class") return codesIn(program, refs, entity.node, path);
	if (isFunction(node)) return [{ path, node }];
	if (isClass(node))
		return [
			{ path, node },
			...node.body.body.flatMap((member): Code[] => {
				if (member.type === "StaticBlock" || member.key.type === "PrivateIdentifier") return [];
				if (member.type === "MethodDefinition" && member.kind === "constructor") return [];
				const at = [...path, ...(member.static ? [] : ["prototype"]), keyOf(member, program)];
				if (member.type === "PropertyDefinition") return member.static ? codesIn(program, refs, member.value, at) : [];
				const last = at.pop() ?? "";
				return [{ path: [...at, member.kind === "method" ? last : `${member.kind} ${last}`], node: member }];
			}),
		];
	switch (node?.type) {
		case "ArrayExpression": {
			return node.elements.flatMap((element, index) => codesIn(program, refs, element, [...path, String(index)]));
		}

		case "ObjectExpression": {
			const found: Code[] = [];
			for (const property of node.properties) {
				if (property.type !== "Property" || property.computed) continue;
				const name = keyOf(property, program);
				const at = [...path, property.kind === "init" ? name : `${property.kind} ${name}`];
				if (property.method || property.kind !== "init") found.push({ path: at, node: property });
				else found.push(...codesIn(program, refs, property.value, at));
			}

			return found;
		}

		case "CallExpression": {
			return program.textOf(node.callee) === "Object.freeze" ? codesIn(program, refs, node.arguments[0], path) : [];
		}

		default: {
			return [];
		}
	}
};

export const textsIn = (program: Program, refs: Reading["refs"], node: Node): Texts =>
	Object.fromEntries(
		codesIn(program, refs, node as AnyNode).map((code) => [
			code.path.map((name) => `.${name}`).join(""),
			program.textOf(code.node),
		]),
	);

const partAt = (root: unknown, path: readonly string[]): unknown => {
	let part = root;
	for (const key of path) part = Object(part) === part ? Reflect.get(part as object, key) : undefined;
	return part;
};

const codeAt = (root: unknown, { path, node }: Code): unknown => {
	const last = path.at(-1);
	if (last === undefined) return root;
	const { kind } = node as MethodDefinition;
	const isAccessor = kind === "get" || kind === "set";
	const owner = new Object(partAt(root, path.slice(0, -1))) as object;
	const key = Reflect.ownKeys(owner).find((one) => String(one) === (isAccessor ? last.slice(4) : last));
	const property = key === undefined ? undefined : Object.getOwnPropertyDescriptor(owner, key);
	return property && Reflect.get(property, isAccessor ? kind : "value");
};

const startOf = ({ loc }: Node): Position => loc!.start;

const isBorrowed = (program: Program, session: Session, node: ClassNode, code: unknown): boolean => {
	type Location = { scriptId: string; lineNumber: number; columnNumber: number };
	const members = node.body.body;
	const methods = codesIn(program, new Map(), node).filter(
		(one) => members.includes(one.node as MethodDefinition) && /\bsuper\b/.test(program.textOf(one.node)),
	);
	if (methods.length === 0) return false;
	const made = parseCode(textOf(code)) as ClassNode;
	const maker = made.body.body.find((one) => one.type === "MethodDefinition" && one.kind === "constructor");
	const first = startOf((maker as MethodDefinition | undefined)?.value ?? made);
	const placeIn = (one: unknown): Location => hiddenIn(session, one, "[[FunctionLocation]]")?.value as Location;
	const from = placeIn(code);
	return methods.some((one) => {
		const at = placeIn(codeAt(code, one));
		const { line, column } = startOf(
			(made.body.body[members.indexOf(one.node as MethodDefinition)] as MethodDefinition).value,
		);
		const isHere
			= at.lineNumber - from.lineNumber === line - first.line
				&& at.columnNumber - (line === first.line ? from.columnNumber - first.column : 0) === column;
		return at.scriptId !== from.scriptId || !isHere;
	});
};

const isSameCode = (one: string, other: string): boolean => {
	if (one === other) return true;
	const [left, right] = [parseCode(one), parseCode(other)];
	return left !== undefined && right !== undefined && isSame(left, right);
};

export const changedBy = (name: string, change: Node): Unknown =>
	new Unknown(
		`something changes \`${name || "the default export"}\`, which is outside the proof`,
		change,
		"make it inside the function, or don't change it",
	);

export class Replaced extends Error {
	readonly url: string;

	readonly code: string;

	constructor(name: string, url: string, code: string) {
		super(name);
		this.url = url;
		this.code = code;
	}
}

const textFor = (value: unknown): string | undefined => {
	if (typeof value === "function") {
		const code = parseCode(textOf(value));
		return isFunction(code) ? `(${textOf(value)})` : undefined;
	}

	if (typeof value === "bigint") return `${value}n`;
	if (Object.is(value, -0)) return "-0";
	if (typeof value === "string") return JSON.stringify(value);
	return Object(value) === value || typeof value === "symbol" ? undefined : String(value);
};

const notTheSame = (program: Program, { entity, value }: Outside): Error => {
	const change = program.changeOf(entity.node);
	if (change) return changedBy(entity.name, change);
	const code = entity.kind === "class" ? undefined : textFor(value);
	const isNew = typeof value !== "function" || textOf(value) !== program.textOf(entity.node);
	if (isNew && code !== undefined && (entity.kind === "constant") === (typeof value !== "function")) {
		const { url } = placeOf(entity.node);
		const { text } = program.module(url);
		const { start, end, type } = entity.node;
		const made = type === "FunctionDeclaration" ? `const ${entity.name} = ${code};` : code;
		const lines = text.slice(start, end).split("\n").length - made.split("\n").length;
		return new Replaced(
			entity.name,
			url,
			`${text.slice(0, start)}${made}${"\n".repeat(Math.max(0, lines))}${text.slice(end)}`,
		);
	}

	return new Unknown(
		`\`${entity.name || "the default export"}\` isn't what its file says: something changes it, or replaces it, before this proof runs`,
		entity.node,
		"give it its final value where it's made, or pass it as a parameter. A mock has to be a plain function",
	);
};

type Use = Outside["entity"] | { real: unknown };

const realAt = (url: string, path: readonly string[]): unknown => partAt(process.getBuiltinModule(url), path);

const usesIn = ({ calls, refs }: Reading): [use: Node, entity: Use][] => [
	...[...refs].flatMap(([use, entity]): [Node, Use][] => {
		if ("node" in entity) return [[use, entity]];
		if (entity.kind === "module") return [[use, { real: realAt(entity.url, [entity.name]) }]];
		if (entity.kind === "value") return [[use, { real: entity.value }]];
		return entity.kind === "global" ? [[use, { real: partAt(globalThis, entity.name.split(".")) }]] : [];
	}),
	...[...calls].flatMap(([call, one]): [Node, Use][] => {
		const use = (call as CallExpression).callee;
		if (one.kind === "assert") return [[use, { real: realAt(one.url, one.path) }]];
		return one.kind === "math" ? [[use, { real: partAt(globalThis, one.name.split(".")) }]] : [];
	}),
];

export const outsideOf = (program: Program, reading: Reading, rule: unknown): Outside[] => {
	const session = new Session();
	session.connect();
	try {
		const found = new Map<Node, Outside>();
		const uses = usesIn(reading);
		const queue: { node: Node; code: unknown; from: Outside | undefined }[] = [
			{ node: reading.rule, code: rule, from: undefined },
		];
		const add = (outside: Outside, codes: readonly Code[]): void => {
			const known = found.get(outside.entity.node);
			if (known && !Object.is(known.value, outside.value)) throw notTheSame(program, outside);
			if (known) return;
			found.set(outside.entity.node, outside);
			queue.push(...codes.map((one) => ({ node: one.node, code: codeAt(outside.value, one), from: outside })));
		};

		for (let next = queue.pop(); next; next = queue.pop()) {
			const { node, code, from } = next;
			const { url } = placeOf(node);
			const pairs = typeof code === "function" ? program.match(node, textOf(code)) : undefined;
			if (!pairs) {
				if (from) throw notTheSame(program, from);
				throw new Unknown("the rule that runs isn't the one in the file", node);
			}

			if (from && isClass(node) && isBorrowed(program, session, node, code)) throw notTheSame(program, from);
			const nameOf = (use: Node): string[] => {
				const { object, property, type } = use as MemberExpression;
				if (type !== "MemberExpression" || pairs.has(use)) return pathOf(pairs.get(use) ?? use);
				return [...nameOf(object), ...pathOf(property)];
			};

			let scopes: object[] | undefined;
			for (const [use, entity] of uses) {
				if (placeOf(use).url !== url || use.start < node.start || use.end > node.end) continue;
				scopes ??= scopesOf(session, code);
				const [name = "", ...rest] = nameOf(use);
				const scope = scopes.find((one) => name in one);
				const parent = isClass(node) ? node.superClass : undefined;
				const above: unknown = parent ? Object.getPrototypeOf(code) : undefined;
				if (parent && parent !== use && "node" in entity && parent.start <= use.start && use.end <= parent.end) {
					const at = nameOf(parent).slice(rest.length + 1);
					const codes = codesIn(program, reading.refs, entity.node).filter(({ path }) =>
						at.every((key, index) => path[index] === key));
					const shape = reading.classes.find((one) => one.node === codes[0]?.node);
					if (!shape) throw new Unknown("can't read the class that this one extends", parent, "give it a name");
					add(
						{ entity: shape, value: above },
						codes.map(({ node: part, path }) => ({ node: part, path: path.slice(at.length) })),
					);
					if (!scope) continue;
				}

				const value
					= parent === use ? above : partAt(scope ? Reflect.get(scope, name) : Reflect.get(globalThis, name), rest);
				if ("real" in entity) {
					if (Object.is(value, entity.real)) continue;
					throw new Unknown(
						`\`${program.textOf(use)}\` is something else in this test than in this file`,
						use,
						"use another name for it in the test",
					);
				}

				add({ entity, value }, codesIn(program, reading.refs, entity.node));
			}
		}

		return found.values().toArray();
	} finally {
		session.disconnect();
	}
};

const isSamePart = (one: unknown, other: unknown): boolean => {
	if (typeof one !== "object" || one === null || typeof other !== "object" || other === null)
		return Object.is(one, other);
	const [left, right] = [one, other] as [Record<string, string>, Record<string, string>];
	if (left["code"] !== undefined && right["code"] !== undefined) return isSameCode(left["code"], right["code"]);
	return left["same"] === right["same"] && left["builtIn"] === right["builtIn"];
};

export const mustBeReal = (program: Program, outside: readonly Outside[], seen: readonly Seen[]): void => {
	const known = new Map<object, number>();
	for (const [index, one] of outside.entries()) {
		const parts = partsOf(one.value, known);
		const expected = seen[index]?.parts ?? [];
		if (parts.length !== expected.length || parts.some((part, at) => !isSamePart(expected[at], part)))
			throw notTheSame(program, one);
	}
};
