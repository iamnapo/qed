import assert from "node:assert/strict";
import test from "node:test";
import { compileFunction } from "node:vm";

import {
	bigBinary,
	bigCompare,
	double,
	doubleLiteral,
	DOUBLES,
	whole,
	type BigIntValue,
	type Context,
	type Numbers,
	type NumberValue,
} from "../source/model.ts";
import { and, literal } from "../source/terms.ts";
import { open } from "../source/z3.ts";

const ROUNDS = 10_000;
const BATCH = 500;
const MATHS = new Set([
	"Math.abs",
	"Math.ceil",
	"Math.floor",
	"Math.max",
	"Math.min",
	"Math.trunc",
	"Number.isInteger",
	"Number.isSafeInteger",
]);
const ARITHMETIC = ["+", "-", "*", "/", "%"];
const COMPARISONS = new Set(["<", "<=", ">", ">=", "==="]);
const AWKWARD = [
	0,
	-0,
	1,
	-1,
	2,
	-2,
	3,
	-3,
	5,
	-5,
	6,
	7,
	10,
	0.5,
	-0.5,
	1.5,
	-1.5,
	2.5,
	0.1,
	0.2,
	0.3,
	Number.NaN,
	Number.POSITIVE_INFINITY,
	Number.NEGATIVE_INFINITY,
	2 ** 31,
	2 ** 32,
	2 ** 52,
	2 ** 52 + 0.5,
	2 ** 53 - 1,
	2 ** 53,
	2 ** 53 + 2,
	-(2 ** 53),
	-(2 ** 53 - 1),
	94_906_265,
	94_906_266,
	Number.MAX_VALUE,
	-Number.MAX_VALUE,
	Number.MIN_VALUE,
	-Number.MIN_VALUE,
	Number.EPSILON,
	1e21,
	1 / 3,
];

let seed = 1;
const random = (): number => {
	seed = (seed * 48_271) % 2_147_483_647;
	return seed / 2_147_483_647;
};

const pick = <T>(values: readonly T[]): T => values[Math.floor(random() * values.length)] as T;
const sign = (): number => (random() < 0.5 ? -1 : 1);
const randomDouble = (): number => {
	if (random() < 0.5) return pick(AWKWARD);
	return random() < 0.5
		? sign() * random() * 2 ** Math.floor(random() * 60)
		: (sign() * Math.floor(random() * 100)) / pick([1, 2, 4, 10]);
};

const randomWhole = (): number => {
	if (random() < 0.4) return pick(AWKWARD.filter((value) => Number.isInteger(value) && Math.abs(value) <= 2 ** 53));
	return random() < 0.5
		? sign() * Math.floor(random() * 40)
		: sign() * Math.floor(random() * 2 ** Math.floor(random() * 53));
};

const randomBig = (): bigint => {
	if (random() < 0.5) return BigInt(Math.floor(random() * 40) - 20);
	return (
		BigInt(sign())
		* BigInt(Math.floor(random() * 2 ** 53))
		* (random() < 0.5 ? 1n : BigInt(Math.floor(random() * 2 ** 53)))
	);
};

const isExact = (value: number): boolean => Number.isInteger(value) && Math.abs(value) <= 2 ** 53;

const staysExact = (operator: string, left: number, right: number, result: number): boolean => {
	if (operator === "+") return isExact(result) && BigInt(left) + BigInt(right) === BigInt(result);
	if (operator === "-") return isExact(result) && BigInt(left) - BigInt(right) === BigInt(result);
	return isExact(result);
};

const functions: Record<string, (a: number, b: number) => boolean | number> = {};

const real = (operator: string, [left = 0, right = 0]: number[]): boolean | number => {
	const code = MATHS.has(operator) ? `${operator}(a, b)` : `a ${operator} b`;
	functions[operator] ??= compileFunction(`return ${code}`, ["a", "b"]) as (a: number, b: number) => boolean | number;
	return functions[operator](left, right);
};

const contextFor = (needs: string[]): Context => ({
	node: { start: 0, end: 0, type: "Literal" },
	name: (term) => term,
	fresh: () => "0",
	need: (goal) => {
		needs.push(goal);
	},
	note: String,
});

const modelOf = (
	numbers: Numbers,
	operator: string,
	values: NumberValue[],
	context: Context,
): { isBoolean: boolean; term: string } => {
	const [left, right] = values as [NumberValue, NumberValue];
	if (COMPARISONS.has(operator)) return { isBoolean: true, term: numbers.compare(operator, left, right, context) };
	if (MATHS.has(operator)) {
		const result = numbers.math(
			operator,
			operator.endsWith("min") || operator.endsWith("max") ? values : [left],
			context,
		) as NumberValue;
		return {
			isBoolean: (result.type as string) === "boolean",
			term: (result.type as string) === "boolean" ? result.term : numbers.plain(result, context).term,
		};
	}

	return { isBoolean: false, term: numbers.plain(numbers.binary(operator, left, right, context), context).term };
};

const check = async (facts: { text: string; term: string }[], prelude: readonly string[]): Promise<void> => {
	const solver = await open();
	try {
		for (const line of prelude) solver.declare(line);
		for (let start = 0; start < facts.length; start += BATCH) {
			const batch = facts.slice(start, start + BATCH);
			const { answer, reason } = await solver.solve([`(not ${and(batch.map(({ term }) => term))})`], {
				steps: 2 ** 31,
				fresh: true,
			});
			if (answer === "unsat") continue;
			for (const { text, term } of batch) {
				const one = await solver.solve([`(not ${term})`], { steps: 2 ** 31, fresh: true });
				assert.equal(one.answer, "unsat", `${text} ${reason}`);
			}

			assert.fail("a batch failed, and none of its parts did");
		}
	} finally {
		solver.stop();
	}
};

for (const operator of [...ARITHMETIC, ...COMPARISONS, ...MATHS]) {
	await test(`doubles: ${operator}`, async () => {
		const facts = Array.from({ length: ROUNDS }, () => {
			const inputs = [randomDouble(), randomDouble()];
			const values = inputs.map((value): NumberValue => ({ type: "number", term: doubleLiteral(value) }));
			const expected = real(operator, inputs);
			const { term } = modelOf(double, operator, values, contextFor([]));
			return {
				text: `${inputs.join(` ${operator} `)} = ${expected}`,
				term: `(= ${term} ${typeof expected === "boolean" ? expected : doubleLiteral(expected)})`,
			};
		});
		await check(facts, DOUBLES);
	});

	await test(`whole numbers: ${operator}`, async () => {
		let exact = 0;
		const facts = Array.from({ length: ROUNDS }, () => {
			const inputs = [randomWhole(), randomWhole()] as const;
			const values = inputs.map((value): NumberValue => ({ type: "number", term: literal(value) }));
			const expected = real(operator, [...inputs]);
			const needs: string[] = [];
			const { term } = modelOf(whole, operator, values, contextFor(needs));
			const fits = typeof expected === "boolean" || staysExact(operator, ...inputs, expected);
			if (fits) exact += 1;
			const result
				= fits
					? typeof expected === "boolean"
						? String(expected)
						: literal(expected)
					: "0";
			return {
				text: `${inputs.join(` ${operator} `)} = ${expected}`,
				term: fits ? and([...needs, `(= ${term} ${result})`]) : `(not ${and(needs)})`,
			};
		});
		assert.ok(exact > ROUNDS / 10);
		await check(facts, []);
	});
}

const valueFor = (value: number, numbers: Numbers): NumberValue =>
	random() < 0.3
		? numbers.constant(value)
		: { type: "number", term: numbers === whole ? literal(value) : doubleLiteral(value) };

for (const isStrict of [true, false]) {
	const isSame = (left: number, right: number): boolean =>
		Object.is(left, right) || (!isStrict && left === right);
	await test(`both: equal, ${isStrict ? "strict" : "loose"}`, async () => {
		const facts = Array.from({ length: ROUNDS * 2 }, (_, index) => {
			const numbers = index % 2 === 0 ? whole : double;
			const left = numbers === whole ? randomWhole() : randomDouble();
			const other = numbers === whole ? randomWhole() : randomDouble();
			const right = random() < 0.5 ? pick([left, -left]) : other;
			const needs: string[] = [];
			const sides = [valueFor(left, numbers), valueFor(right, numbers)] as const;
			const term = numbers.same(...sides, isStrict, contextFor(needs));
			const isUnsure
				= isStrict
					&& numbers === whole
					&& left === 0
					&& right === 0
					&& sides.some(({ constant }) => constant === undefined);
			return {
				text: `${left} and ${right}`,
				term: isUnsure ? `(not ${and(needs)})` : and([...needs, `(= ${term} ${isSame(left, right)})`]),
			};
		});
		await check(facts, DOUBLES);
	});
}

await test("whole numbers: rounding a division", async () => {
	const facts = Array.from({ length: ROUNDS * 3 }, (_, index) => {
		const operator = ["Math.ceil", "Math.floor", "Math.trunc"][index % 3]!;
		const [left, right] = [randomWhole(), randomWhole() || 1];
		const needs: string[] = [];
		const context = contextFor(needs);
		const divided = whole.binary(
			"/",
			{ type: "number", term: literal(left) },
			{ type: "number", term: literal(right) },
			context,
		);
		const { term } = modelOf(whole, operator, [divided], context);
		const expected = real(operator, [left / right]) as number;
		return {
			text: `${operator}(${left} / ${right}) = ${expected}`,
			term: and([...needs, `(= ${term} ${literal(expected)})`]),
		};
	});
	await check(facts, []);
});

await test("whole numbers: is a division whole", async () => {
	const facts = Array.from({ length: ROUNDS * 2 }, (_, index) => {
		const operator = ["Number.isInteger", "Number.isSafeInteger"][index % 2]!;
		const [left, right] = [randomWhole(), randomWhole() || 1];
		const needs: string[] = [];
		const context = contextFor(needs);
		const divided = whole.binary(
			"/",
			{ type: "number", term: literal(left) },
			{ type: "number", term: literal(right) },
			context,
		);
		const { term } = modelOf(whole, operator, [divided], context);
		return {
			text: `${operator}(${left} / ${right})`,
			term: and([...needs, `(= ${term} ${real(operator, [left / right])})`]),
		};
	});
	await check(facts, []);
});

await test("whole numbers: fractions and infinities as constants", async () => {
	const facts = Array.from({ length: ROUNDS * 2 }, () => {
		const [left, constant] = [randomWhole(), randomDouble()];
		const operator = pick([...COMPARISONS, "*", "Math.min", "Math.max"]);
		const isLeft = random() < 0.5;
		const sides: NumberValue[] = [{ type: "number", term: literal(left) }, whole.constant(constant)];
		const needs: string[] = [];
		const { term } = modelOf(whole, operator, isLeft ? sides : sides.toReversed(), contextFor(needs));
		const expected = real(operator, isLeft ? [left, constant] : [constant, left]);
		const text = `${left} ${operator} ${constant} = ${expected}`;
		if (typeof expected === "boolean") return { text, term: and([...needs, `(= ${term} ${expected})`]) };
		return {
			text,
			term: isExact(expected) ? `(=> ${and(needs)} (= ${term} ${literal(expected)}))` : `(not ${and(needs)})`,
		};
	});
	await check(facts, []);
});

await test("whole numbers: **", async () => {
	const facts = Array.from({ length: ROUNDS }, () => {
		const power = Math.floor(random() * 12);
		const base = random() < 0.5 ? Math.floor(random() * 60) - 30 : randomWhole();
		const needs: string[] = [];
		const result = whole.binary(
			"**",
			{ type: "number", term: literal(base) },
			whole.constant(power),
			contextFor(needs),
		);
		const expected = base ** power;
		return {
			text: `${base} ** ${power} = ${expected}`,
			term: isExact(expected) ? and([...needs, `(= ${result.term} ${literal(expected)})`]) : `(not ${and(needs)})`,
		};
	});
	await check(facts, []);
});

await test("both: negation and truth", async () => {
	const facts = Array.from({ length: ROUNDS }, () => {
		const [float, integer] = [randomDouble(), randomWhole()];
		const context = contextFor([]);
		const one: NumberValue = { type: "number", term: doubleLiteral(float) };
		const other: NumberValue = { type: "number", term: literal(integer) };
		return {
			text: `-${float}, -${integer}`,
			term: and([
				`(= ${double.negate(one, context).term} ${doubleLiteral(-float)})`,
				`(= ${double.truthy(one, context)} ${Boolean(float)})`,
				`(= ${whole.negate(other, context).term} ${literal(-integer)})`,
				`(= ${whole.truthy(other, context)} ${Boolean(integer)})`,
			]),
		};
	});
	await check(facts, DOUBLES);
});

for (const operator of [...ARITHMETIC, ...COMPARISONS, "**"]) {
	await test(`bigints: ${operator}`, async () => {
		const code = compileFunction(`return a ${operator} b`, ["a", "b"]) as (a: bigint, b: bigint) => bigint | boolean;
		const facts = Array.from({ length: ROUNDS }, () => {
			const [left, right] = [randomBig(), operator === "**" ? BigInt(Math.floor(random() * 9)) : randomBig()];
			if (COMPARISONS.has(operator))
				return {
					text: `${left} ${operator} ${right}`,
					term: `(= ${bigCompare(operator, literal(left), literal(right))} ${code(left, right)})`,
				};
			const needs: string[] = [];
			const sides = [left, right].map((value): BigIntValue => ({
				type: "bigint",
				term: literal(value),
				constant: value,
			})) as [BigIntValue, BigIntValue];
			const { term } = bigBinary(operator, ...sides, contextFor(needs));
			if (right === 0n && (operator === "/" || operator === "%"))
				return { text: `${left} ${operator} 0`, term: `(not ${and(needs)})` };
			return {
				text: `${left} ${operator} ${right}`,
				term: and([...needs, `(= ${term} ${literal(code(left, right) as bigint)})`]),
			};
		});
		await check(facts, []);
	});
}
