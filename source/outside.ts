import { isProxy } from "node:util/types";

import { isBuiltIn, textOf } from "./builtins.ts";

export type Texts = Record<string, string>;
export type Seen = { isReadable: boolean; parts: unknown[] };

const isObject = (value: unknown): value is object =>
	(typeof value === "object" && value !== null) || typeof value === "function";

const CONTENTS = new Map<unknown, (value: unknown) => unknown[]>([
	[null, () => []],
	[Array.prototype, () => []],
	[Object.prototype, () => []],
	[Date.prototype, (value) => [(value as Date).getTime()]],
	[
		Map.prototype,
		(value) => [...(value as Map<unknown, unknown>).keys(), ...(value as Map<unknown, unknown>).values()],
	],
	[RegExp.prototype, (value) => [String(value)]],
	[Set.prototype, (value) => [...(value as Set<unknown>)]],
]);

const contentsOf = (value: object): unknown[] => {
	if (typeof value === "function") return [];
	try {
		return CONTENTS.get(Object.getPrototypeOf(value))?.(value) ?? [];
	} catch {
		return [];
	}
};

const propertiesOf = (value: object): [name: string, item: unknown, flags: number][] =>
	Reflect.ownKeys(value).flatMap((key): [string, unknown, number][] => {
		const property = Object.getOwnPropertyDescriptor(value, key) ?? {};
		const flags = (property.enumerable ? 1 : 0) + (property.writable ? 2 : 0);
		const name = String(key);
		if (name === "name" && typeof value === "function" && typeof property.value === "string") return [];
		if ("value" in property) return [[name, property.value, flags]];
		return [
			[`get ${name}`, Reflect.get(property, "get"), flags],
			[`set ${name}`, Reflect.get(property, "set"), flags],
		];
	});

const itemsOf = (value: object): unknown[] => {
	const properties = propertiesOf(value);
	return [
		Object.isExtensible(value),
		properties.length,
		Object.getPrototypeOf(value),
		...properties.flat(),
		...contentsOf(value),
	];
};

const OWN = new Set(["constructor", "length", "name"]);

export const isReadable = (value: unknown, texts: Texts, path = "", seen = new Set<unknown>()): boolean => {
	if (!isObject(value) || seen.has(value)) return true;
	if (isProxy(value)) return false;
	seen.add(value);
	const isCode = typeof value === "function";
	const text = texts[path];
	if (isCode && text?.replace(/^static\s+/, "") !== textOf(value)) return false;
	const isShape = path.endsWith(".prototype") && texts[path.slice(0, -".prototype".length)] !== undefined;
	if (!isCode && !isShape && !CONTENTS.has(Object.getPrototypeOf(value))) return false;
	return (
		propertiesOf(value).every(
			([name, item]) =>
				(isCode && OWN.has(name))
				|| (isShape && name === "constructor")
				|| item === undefined
				|| isReadable(item, texts, `${path}.${name}`, seen),
		) && contentsOf(value).every((item) => isReadable(item, {}, "", seen))
	);
};

export const isPlain = (value: unknown, known = new Map<object, boolean>()): boolean => {
	if (!isObject(value)) return true;
	const before = known.get(value);
	if (before !== undefined) return before;
	known.set(value, false);
	const prototype: unknown = Object.getPrototypeOf(value);
	const isOne
		= (prototype === Array.prototype || prototype === Object.prototype)
			&& Object.values(value).every((item) => isPlain(item, known));
	known.set(value, isOne);
	return isOne;
};

const isSameTable = (value: object, before: readonly unknown[]): boolean => {
	if (!Array.isArray(value)) {
		let index = 0;
		for (const key in value) {
			if (!Object.is((value as Record<string, unknown>)[key], before[index])) return false;
			index += 1;
		}

		return index === before.length;
	}

	return value.length === before.length && before.every((item, index) => Object.is(item, value[index]));
};

export const watch = (
	roots: readonly { name: string; value: unknown }[],
): ((isThorough: boolean) => string | undefined) => {
	const known = new Map<object, { name: string; items: unknown[]; table: unknown[] | undefined; isOpen: boolean }>();
	for (const { name, value: root } of roots) {
		const queue = [root];
		while (queue.length > 0) {
			const value = queue.pop();
			if (!isObject(value) || known.has(value) || isBuiltIn(value)) continue;
			const items = itemsOf(value);
			const prototype: unknown = Object.getPrototypeOf(value);
			const isTable
				= (prototype === Array.prototype || prototype === Object.prototype)
					&& propertiesOf(value).every(([key, , flags]) => flags === 3 || key === "length");
			known.set(value, {
				name,
				items,
				table: isTable ? Object.values(value) : undefined,
				isOpen: Object.isExtensible(value),
			});
			for (const item of items) queue.push(item);
		}
	}

	const all = [...known];
	return (isThorough) =>
		all.find(([value, { items, table, isOpen }]) => {
			if (table && !isThorough) return Object.isExtensible(value) !== isOpen || !isSameTable(value, table);
			const now = itemsOf(value);
			return now.length !== items.length || now.some((item, index) => !Object.is(item, items[index]));
		})?.[1].name;
};

export const partsOf = (root: unknown, known: Map<object, number>): unknown[] => {
	const parts: unknown[] = [];
	const queue = [root];
	while (queue.length > 0) {
		const value = queue.pop();
		if (typeof value === "symbol") {
			parts.push(String(value));
		} else if (!isObject(value)) {
			parts.push(value);
		} else if (isProxy(value) || isBuiltIn(value)) {
			parts.push({ builtIn: isProxy(value) ? "Proxy" : isBuiltIn(value) });
		} else if (known.has(value)) {
			parts.push({ same: known.get(value) });
		} else {
			known.set(value, known.size);
			parts.push({ code: typeof value === "function" ? textOf(value) : "" });
			for (const item of itemsOf(value)) queue.push(item);
		}
	}

	return parts;
};

export const levelsOf = (root: unknown, most: number): number => {
	const known = new Set<unknown>();
	let count = 0;
	let layer = [root];
	while (layer.length > 0 && count <= most) {
		count += 1;
		const next: unknown[] = [];
		for (const value of layer) {
			if (!isObject(value) || known.has(value)) continue;
			known.add(value);
			for (const item of Object.values(value) as unknown[]) next.push(item);
			for (const item of contentsOf(value)) next.push(item);
		}

		layer = next;
	}

	return count;
};

const fieldsOf = (value: unknown): unknown[] => (isObject(value) ? itemsOf(value).slice(3) : []);

export const isAlike = (one: unknown, other: unknown, seen = new Map<unknown, unknown>()): boolean => {
	if (!isObject(one) || !isObject(other)) return Object.is(one, other);
	if (seen.has(one)) return seen.get(one) === other;
	seen.set(one, other);
	if (typeof one === "function" || typeof other === "function") return typeof one === typeof other;
	if (Object.getPrototypeOf(one) !== Object.getPrototypeOf(other)) return false;
	const [left, right] = [fieldsOf(one), fieldsOf(other)];
	return left.length === right.length && left.every((item, index) => isAlike(item, right[index], seen));
};
