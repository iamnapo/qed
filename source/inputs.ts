import { calculate } from "./model.ts";

import type { Expression, Node } from "acorn";

import type { Input, InputType, Reading } from "./reader.ts";

export type Box = { type: InputType; low: bigint | undefined; high: bigint | undefined };

const LARGEST = 2n ** 53n - 1n;
const ROWS = 1500;
const RANDOM_ROWS = 500;
const COMPARISONS: Record<string, string> = { "<": ">", "<=": ">=", "===": "===", ">": "<", ">=": "<=" };

export const boxesOf = ({ rule, inputs, refs, calls }: Reading, constants: Map<Node, unknown>): Box[] => {
	const boxes = inputs.map(({ type }): Box => ({
		type,
		low: type === "int" ? -LARGEST : undefined,
		high: type === "int" ? LARGEST : undefined,
	}));
	const known = new Set<string>();
	const constant = (node: Expression): bigint | number | undefined => {
		if (node.type === "Literal")
			return typeof node.value === "number" || typeof node.value === "bigint" ? node.value : undefined;
		if (node.type === "UnaryExpression" && node.operator === "-") {
			const value = constant(node.argument);
			return value === undefined ? undefined : -value;
		}

		if (node.type === "BinaryExpression" && ["*", "**", "+", "-"].includes(node.operator)) {
			const [left, right] = [constant(node.left as Expression), constant(node.right)];
			return typeof left === "number" && typeof right === "number" ? calculate(node.operator, left, right) : undefined;
		}

		const entity = refs.get(node);
		const value
			= entity?.kind === "value"
				? entity.value
				: entity?.kind === "constant"
					? constants.get(entity.node)
					: undefined;
		return typeof value === "number" || typeof value === "bigint" ? value : undefined;
	};

	const inputAt = (node: Expression): number =>
		node.type === "Identifier" && !refs.has(node) && known.has(node.name)
			? inputs.findIndex(({ name }) => name === node.name)
			: -1;
	const narrow = (index: number, operator: string, limit: bigint | number): void => {
		const box = boxes[index];
		if (
			!box
			|| box.type === "boolean"
			|| box.type === "number"
			|| (typeof limit === "number" && !Number.isFinite(limit))
		)
			return;
		const floor = typeof limit === "bigint" ? limit : BigInt(Math.floor(limit));
		const ceiling = typeof limit === "bigint" ? limit : BigInt(Math.ceil(limit));
		const high = { "<": ceiling - 1n, "<=": floor, "===": floor }[operator];
		const low = { "===": ceiling, ">": floor + 1n, ">=": ceiling }[operator];
		if (high !== undefined && (box.high === undefined || high < box.high)) box.high = high;
		if (low !== undefined && (box.low === undefined || low > box.low)) box.low = low;
	};

	const between: [left: number, operator: string, right: number][] = [];
	const isSafe = (node: Expression): boolean => {
		switch (node.type) {
			case "BinaryExpression":
			case "LogicalExpression": {
				return isSafe(node.left as Expression) && isSafe(node.right);
			}

			case "UnaryExpression": {
				return isSafe(node.argument);
			}

			default: {
				const type = inputs[inputAt(node)]?.type ?? typeof constant(node);
				return ["boolean", "int", "number"].includes(type);
			}
		}
	};

	const read = (node: Expression): boolean => {
		if (node.type === "LogicalExpression" && node.operator === "&&") return read(node.left) && read(node.right);
		if (node.type !== "BinaryExpression" || !COMPARISONS[node.operator]) return false;
		const left = node.left as Expression;
		const sides = [left, node.right].map((side) => ({ index: inputAt(side), value: constant(side) })) as [
			{ index: number; value: bigint | number | undefined },
			{ index: number; value: bigint | number | undefined },
		];
		if (sides.some(({ index, value }) => index === -1 && value === undefined)) return false;
		const [one, other] = sides;
		if (one.index !== -1 && other.index !== -1) between.push([one.index, node.operator, other.index]);
		if (one.index !== -1 && other.value !== undefined) narrow(one.index, node.operator, other.value);
		if (other.index !== -1 && one.value !== undefined) narrow(other.index, COMPARISONS[node.operator] ?? "", one.value);
		return true;
	};

	for (const statement of rule.body.type === "BlockStatement" ? rule.body.body : []) {
		if (
			statement.type === "VariableDeclaration"
			&& statement.declarations.every(({ init }) => init && calls.get(init)?.kind === "any")
		) {
			for (const { id } of statement.declarations) if (id.type === "Identifier") known.add(id.name);
			continue;
		}

		if (statement.type !== "ExpressionStatement" || calls.get(statement.expression)?.kind !== "assume") break;
		const [condition] = (statement.expression as Extract<Expression, { type: "CallExpression" }>).arguments;
		if (!read(condition as Expression) && !isSafe(condition as Expression)) break;
	}

	const relate = (index: number, operator: string, { low, high }: Box): void => {
		if (!operator.startsWith(">") && high !== undefined) narrow(index, operator === "===" ? "<=" : operator, high);
		if (!operator.startsWith("<") && low !== undefined) narrow(index, operator === "===" ? ">=" : operator, low);
	};

	for (const _ of inputs) {
		for (const [left, operator, right] of between) {
			relate(left, operator, boxes[right]!);
			relate(right, COMPARISONS[operator] ?? "", boxes[left]!);
		}
	}

	return boxes;
};

const sizeOf = ({ type, low, high }: Box): number => {
	if (type === "boolean") return 2;
	if (type === "number" || low === undefined || high === undefined) return Number.POSITIVE_INFINITY;
	return Math.max(0, Number(high - low) + 1) + (type === "int" && low <= 0n && high >= 0n ? 1 : 0);
};

export const countOf = (boxes: readonly Box[]): number => {
	const sizes = boxes.map((box) => sizeOf(box));
	return sizes.includes(0) ? 0 : sizes.reduce((total, size) => total * size, 1);
};

export const listsOf = (boxes: readonly Box[]): unknown[][] =>
	boxes.map(({ type, low = 0n, high = 0n }) => {
		if (countOf(boxes) === 0) return [];
		if (type === "boolean") return [false, true];
		const values: unknown[] = [];
		for (let value = low; value <= high; value += 1n) values.push(type === "int" ? Number(value) : value);
		if (type === "int" && low <= 0n && high >= 0n) values.push(-0);
		return values;
	});

export type Rows = { rows?: unknown[][]; lists?: unknown[][] };

export const combinations = ({ rows, lists = [] }: Rows): { total: number; rowAt: (index: number) => unknown[] } => ({
	total: rows ? rows.length : lists.reduce((count, list) => count * list.length, 1),
	rowAt(index) {
		if (rows) return rows[index] ?? [];
		let rest = index;
		return lists.map((list) => {
			const value = list[rest % list.length];
			rest = Math.floor(rest / list.length);
			return value;
		});
	},
});

const INTS = [
	0,
	1,
	2,
	3,
	-0,
	4,
	5,
	-1,
	6,
	7,
	8,
	9,
	10,
	-2,
	11,
	12,
	13,
	15,
	16,
	-3,
	21,
	25,
	36,
	49,
	64,
	97,
	100,
	-7,
	127,
	128,
	255,
	256,
	341,
	561,
	999,
	1000,
	1024,
	9999,
	10_000,
	65_536,
	99_999,
	100_000,
	1_000_000,
	2 ** 26,
	94_906_265,
	94_906_266,
	2 ** 27,
	2 ** 31 - 1,
	2 ** 31,
	2 ** 32,
	2 ** 32 + 1,
	1e10,
	1e15,
	2 ** 52,
	2 ** 53 - 2,
	2 ** 53 - 1,
	-(2 ** 31),
	-(2 ** 53 - 1),
];
const NUMBERS = [
	0,
	1,
	0.5,
	-1,
	2,
	Number.NaN,
	-0,
	0.1,
	3,
	0.2,
	1.5,
	Number.POSITIVE_INFINITY,
	0.3,
	-0.5,
	4,
	5,
	6,
	7,
	10,
	Number.NEGATIVE_INFINITY,
	100,
	2.5,
	1 / 3,
	Number.EPSILON,
	1 - Number.EPSILON / 2,
	5e-324,
	2 ** -1022,
	2 ** 31,
	2 ** 53 - 1,
	2 ** 53,
	2 ** 53 + 2,
	1e21,
	1.7976931348623157e308,
	-3,
	-1.5,
	-5e-324,
	-(2 ** 53),
	-1.7976931348623157e308,
];
const BIGINTS = [
	0n,
	1n,
	2n,
	3n,
	-1n,
	4n,
	5n,
	6n,
	7n,
	8n,
	9n,
	10n,
	-2n,
	11n,
	12n,
	13n,
	15n,
	16n,
	-3n,
	25n,
	100n,
	255n,
	341n,
	561n,
	1000n,
	2n ** 32n,
	2n ** 53n,
	2n ** 53n + 1n,
	2n ** 64n,
	10n ** 30n,
	-(2n ** 64n),
];

const RANGE = 2 ** 32;

const randomFrom = (seed: number): (() => number) => {
	let state = seed;
	return () => {
		state = (state + 1_831_565_813) % RANGE;
		let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
		mixed ^= mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed);
		return ((mixed ^ (mixed >>> 14)) >>> 0) / RANGE;
	};
};

const unique = (values: unknown[]): unknown[] =>
	new Map(values.map((value) => [Object.is(value, -0) ? "-0" : value, value])).values().toArray();

const near = (values: readonly (bigint | undefined)[]): bigint[] =>
	values.flatMap((value) => (value === undefined ? [] : [value, value + 1n, value - 1n]));

const valuesFor = ({ type, low, high }: Box, literals: readonly unknown[]): unknown[] => {
	if (type === "boolean") return [false, true];
	const numbers = literals.filter((value) => typeof value === "number");
	if (type === "number")
		return unique([...NUMBERS, ...numbers.flatMap((value) => [value, -value, value - 1, value + 1])]);
	const named = near([
		...numbers.filter((value) => Number.isInteger(value)).map(BigInt),
		...literals.filter((value) => typeof value === "bigint"),
		low,
		high,
	]);
	const inside = (value: bigint): boolean =>
		(low === undefined || value >= low) && (high === undefined || value <= high);
	if (type === "bigint") return unique([...BIGINTS, ...named].filter((value) => inside(value)));
	return unique([
		...INTS.filter((value) => inside(BigInt(value))),
		...named.filter((value) => inside(value)).map(Number),
	]);
};

const size = (value: unknown): number =>
	typeof value === "boolean" || Number.isNaN(value) ? 0 : Math.abs(Number(value));

export const samplesOf = (
	inputs: readonly Input[],
	boxes: readonly Box[],
	literals: readonly unknown[],
): unknown[][] => {
	if (inputs.length === 0) return [[]];
	const lists = boxes.map((box) => valuesFor(box, literals));
	const rows: unknown[][] = [];
	const most = lists.flat().length;
	const fill = (index: number, left: number, row: unknown[]): void => {
		if (rows.length >= ROWS) return;
		const list = lists[index];
		if (!list) {
			if (left === 0) rows.push(row);
			return;
		}

		for (let place = index === lists.length - 1 ? left : 0; place <= left && place < list.length; place += 1)
			fill(index + 1, left - place, [...row, list[place]]);
	};

	for (let total = 0; total < most && rows.length < ROWS; total += 1) fill(0, total, []);
	const random = randomFrom(20_270_101);
	const pick = ({ type, low, high }: Box, list: readonly unknown[]): unknown => {
		if (type === "boolean" || random() < 0.4) return list[Math.floor(random() * list.length)];
		if (type === "number") return (random() - 0.5) * 2 ** Math.floor(random() * 60);
		const least = low ?? (high ?? 2n ** 70n) - 2n ** 71n;
		const width = (high ?? least + 2n ** 71n) - least;
		if (width < 0n) return undefined;
		const scale = 2 ** Math.floor(random() * Math.min(1000, Math.log2(Number(width) + 2)));
		const offset = BigInt(Math.floor(random() * scale));
		const close
			= least <= 0n && -least <= width
				? random() < 0.5 && -offset >= least
					? -offset
					: offset
				: least + offset;
		const value = close > least + width ? least : close;
		return type === "int" ? Number(value) : value;
	};

	for (let count = 0; count < RANDOM_ROWS; count += 1)
		rows.push(boxes.map((box, index) => pick(box, lists[index] ?? [])));
	return rows
		.filter((row) => !row.includes(undefined))
		.map((row) => ({ row, largest: Math.max(...row.map((value) => size(value))) }))
		.toSorted((left, right) => left.largest - right.largest)
		.map(({ row }) => row);
};
