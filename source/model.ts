import { rounds } from "./builtins.ts";
import { Unknown } from "./reader.ts";
import { and, ite, literal, not, or } from "./terms.ts";

import type { Node } from "acorn";

import type { FunctionNode } from "./syntax.ts";

export type Cell = { key: string; name: string };
export type Env = { cells: Map<string, Cell>; parent: Env | undefined };
export type NumberValue = { type: "number"; term: string; constant?: number; ratio?: [over: string, under: string] };
export type BigIntValue = { type: "bigint"; term: string; constant?: bigint };
export type BooleanValue = { type: "boolean"; term: string };
export type Value
	= | BigIntValue
		| BooleanValue
		| NumberValue
		| { type: "function"; node: FunctionNode; env: Env | undefined }
		| { type: "gone"; why: string }
		| { type: "mixed"; cases: [guard: string, value: Value][] }
		| { type: "null" | "undefined" | "unset" }
		| { type: "text"; value: string }
		| { type: "tuple"; keys?: string[]; items: Value[] };

export type Kind = "assert" | "ends" | "reach" | "throw" | "whole";

export type Context = {
	node: Node;
	name: (term: string, sort: string) => string;
	fresh: (sort: string) => string;
	need: (goal: string, kind: Kind, why: string, divisor?: bigint) => void;
	note: (limit: string) => void;
};

export type Numbers = {
	sort: string;
	constant: (value: number) => NumberValue;
	input: (type: "int" | "number", term: string) => string;
	plain: (value: NumberValue, context: Context) => NumberValue;
	negate: (value: NumberValue, context: Context) => NumberValue;
	binary: (operator: string, left: NumberValue, right: NumberValue, context: Context) => NumberValue;
	compare: (operator: string, left: NumberValue, right: NumberValue, context: Context) => string;
	same: (left: NumberValue, right: NumberValue, isStrict: boolean, context: Context) => string;
	truthy: (value: NumberValue, context: Context) => string;
	math: (name: string, values: NumberValue[], context: Context) => Value;
};

export const LIMIT = 9_007_199_254_740_992n;
export const POWER
	= "`**` gives the exact result when it's a whole number up to 2^53. JavaScript leaves its rounding to the engine, and V8 does this";
export const ZERO = "can compare `0` with `-0`, and it tells them apart";
export const BIG = "no bigint grows past the largest that V8 can hold, about a billion bits";

const COMPARE: Record<string, string> = { "<": "<", "<=": "<=", ">": ">", ">=": ">=", "===": "=" };
const FLIP: Record<string, string> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=", "===": "===" };

export const boolean = (term: string): BooleanValue => ({ type: "boolean", term });

export const calculate = (operator: string, left: number, right: number): number => {
	switch (operator) {
		case "+": {
			return left + right;
		}

		case "-": {
			return left - right;
		}

		case "*": {
			return left * right;
		}

		case "/": {
			return left / right;
		}

		case "%": {
			return left % right;
		}

		default: {
			return left ** right;
		}
	}
};

const compareConstants = (operator: string, left: number, right: number): boolean => {
	switch (operator) {
		case "<": {
			return left < right;
		}

		case "<=": {
			return left <= right;
		}

		case ">": {
			return left > right;
		}

		case ">=": {
			return left >= right;
		}

		default: {
			return left === right;
		}
	}
};

const power = (base: string, exponent: number): string =>
	exponent === 0 ? "1" : `(* ${Array.from({ length: exponent }, () => base).join(" ")}${exponent === 1 ? " 1" : ""})`;
const remainder = (left: string, right: string): string =>
	ite(`(>= ${left} 0)`, `(mod ${left} ${right})`, `(- (mod (- ${left}) ${right}))`);
const truncate = (left: string, right: string): string =>
	ite(`(>= ${left} 0)`, `(div ${left} ${right})`, `(- (div (- ${left}) ${right}))`);
const floor = (left: string, right: string): string =>
	ite(`(> ${right} 0)`, `(div ${left} ${right})`, `(div (- ${left}) (- ${right}))`);
const constantMath = (name: string, values: number[], context: Context): number | boolean => {
	if (name === "Math.sqrt") context.note(rounds(name));
	const [owner, method = ""] = name.split(".", 2);
	return (Reflect.get(owner === "Math" ? Math : Number, method) as (...values: number[]) => number | boolean)(
		...values,
	);
};

const isWhole = (value: number): boolean => Number.isInteger(value) && Math.abs(value) <= Number(LIMIT);
const asNumber = (term: string): NumberValue => ({ type: "number", term });
const join = (terms: string[], combine: (left: string, right: string) => string): NumberValue => {
	let all = terms[0] ?? "";
	for (const term of terms.slice(1)) all = combine(all, term);
	return asNumber(all);
};

const sameConstants = ([left, right]: number[], isStrict: boolean): string =>
	String(Object.is(left, right) || (!isStrict && left === right));

const constantsOf = (values: NumberValue[]): number[] | undefined => {
	const constants = values.map(({ constant }) => constant);
	return constants.includes(undefined) ? undefined : (constants as number[]);
};

const notWhole = (context: Context): string => {
	context.need("false", "whole", "can give a fraction, `NaN` or `Infinity`");
	return context.fresh("Int");
};

const plainTerm = (value: NumberValue, context: Context): string => {
	if (value.constant !== undefined) return isWhole(value.constant) ? literal(value.constant) : notWhole(context);
	if (!value.ratio) return value.term;
	const [over, under] = value.ratio;
	const divisor = /^\d+$/.test(under) ? BigInt(under) : undefined;
	context.need(`(= (mod ${over} ${under}) 0)`, "whole", "can give a fraction", divisor);
	return context.name(`(div ${over} ${under})`, "Int");
};

const bounded = (term: string, context: Context): NumberValue => {
	const name = context.name(term, "Int");
	context.need(
		`(and (<= (- ${LIMIT}) ${name}) (<= ${name} ${LIMIT}))`,
		"whole",
		"can go past 2^53, where whole numbers aren't exact",
	);
	return asNumber(name);
};

const fractionOf = (value: number | undefined): [bigint, bigint] | undefined => {
	if (value === undefined || Number.isInteger(value) || !Number.isFinite(value)) return undefined;
	let over = value;
	let under = 1n;
	while (!Number.isInteger(over) && under < LIMIT) {
		over *= 2;
		under *= 2n;
	}

	return Number.isInteger(over) && Math.abs(over) <= Number(LIMIT) ? [BigInt(over), under] : undefined;
};

const fold = (numbers: Numbers, operator: string, [left = 0, right = 0]: number[], context: Context): NumberValue => {
	const result = calculate(operator, left, right);
	if (operator === "**") context.note(isWhole(result) ? POWER : rounds(operator));
	return numbers.constant(result);
};

export const whole: Numbers = {
	sort: "Int",
	constant: (value) => ({ type: "number", term: isWhole(value) ? literal(value) : "", constant: value }),
	input: (_type, term) => `(and (<= (- ${LIMIT - 1n}) ${term}) (<= ${term} ${LIMIT - 1n}))`,
	plain: (value, context) => asNumber(plainTerm(value, context)),
	negate: (value, context) =>
		value.constant === undefined
			? asNumber(context.name(`(- ${plainTerm(value, context)})`, "Int"))
			: whole.constant(-value.constant),
	binary(operator, left, right, context) {
		const constants = constantsOf([left, right]);
		if (constants) return fold(whole, operator, constants, context);
		if (operator === "**") context.note(POWER);
		if (operator === "**") {
			const exponent = right.constant;
			if (exponent === undefined || !Number.isInteger(exponent) || exponent < 0 || exponent > 64)
				throw new Unknown(
					"can't work out `**` unless the power is a small whole number",
					context.node,
					"write the power as a number, as in `n ** 2`",
				);
			return bounded(power(plainTerm(left, context), exponent), context);
		}

		if (operator === "*") {
			for (const [one, other] of [
				[left, right],
				[right, left],
			] as const) {
				const fraction = fractionOf(other.constant);
				if (!fraction) continue;
				const scaled = bounded(`(* ${plainTerm(one, context)} ${literal(fraction[0])})`, context);
				return { type: "number", term: "", ratio: [scaled.term, String(fraction[1])] };
			}
		}

		const a = plainTerm(left, context);
		const b = plainTerm(right, context);
		if (operator === "/" || operator === "%") {
			context.need(not(`(= ${b} 0)`), "whole", "can divide by zero, which gives `NaN` or `Infinity`");
			if (operator === "%") return asNumber(context.name(remainder(a, b), "Int"));
			return { type: "number", term: "", ratio: [a, b] };
		}

		return bounded(`(${operator} ${a} ${b})`, context);
	},
	compare(operator, left, right, context) {
		const constants = constantsOf([left, right]);
		if (constants) return String(compareConstants(operator, constants[0] ?? 0, constants[1] ?? 0));
		if (left.constant !== undefined) return whole.compare(FLIP[operator] ?? operator, right, left, context);
		const a = plainTerm(left, context);
		if (right.constant !== undefined) {
			const { constant } = right;
			if (Number.isInteger(constant)) return `(${COMPARE[operator]} ${a} ${literal(constant)})`;
			if (Number.isNaN(constant) || operator === "===") return "false";
			if (!Number.isFinite(constant)) return String(operator.startsWith("<") === constant > 0);
			return operator.startsWith("<")
				? `(<= ${a} ${literal(Math.floor(constant))})`
				: `(>= ${a} ${literal(Math.ceil(constant))})`;
		}

		return `(${COMPARE[operator]} ${a} ${plainTerm(right, context)})`;
	},
	same(left, right, isStrict, context) {
		const constants = constantsOf([left, right]);
		if (constants) return sameConstants(constants, isStrict);
		const [a, b] = [left, right].map((value) =>
			value.constant === undefined ? whole.plain(value, context) : value) as [NumberValue, NumberValue];
		const equal = whole.compare("===", a, b, context);
		if (isStrict) context.need(or([not(equal), whole.truthy(a, context)]), "whole", ZERO);
		return equal;
	},
	truthy: (value, context) =>
		value.constant === undefined ? not(`(= ${plainTerm(value, context)} 0)`) : String(Boolean(value.constant)),
	math(name, values, context) {
		const constants = constantsOf(values);
		if (constants) {
			const result = constantMath(name, constants, context);
			return typeof result === "boolean" ? boolean(String(result)) : whole.constant(result);
		}

		const [value] = values as [NumberValue];
		if (name === "Number.isInteger" || name === "Number.isSafeInteger") {
			const divides = value.ratio ? `(= (mod ${value.ratio[0]} ${value.ratio[1]}) 0)` : "true";
			if (name === "Number.isInteger") return boolean(divides);
			const term = value.ratio ? context.name(`(div ${value.ratio[0]} ${value.ratio[1]})`, "Int") : value.term;
			return boolean(and([divides, `(< (- ${LIMIT}) ${term})`, `(< ${term} ${LIMIT})`]));
		}

		if (["Math.ceil", "Math.floor", "Math.trunc"].includes(name)) {
			if (!value.ratio) return value;
			const [over, under] = value.ratio;
			const terms: Record<string, string> = {
				"Math.floor": floor(over, under),
				"Math.ceil": `(- ${floor(`(- ${over})`, under)})`,
				"Math.trunc": truncate(over, under),
			};
			return asNumber(context.name(terms[name] ?? "", "Int"));
		}

		if (name === "Math.abs") {
			const term = plainTerm(value, context);
			return asNumber(context.name(ite(`(>= ${term} 0)`, term, `(- ${term})`), "Int"));
		}

		if (name === "Math.min" || name === "Math.max") {
			const neutral = name === "Math.min" ? Number.POSITIVE_INFINITY : Number.NEGATIVE_INFINITY;
			const terms = values.filter(({ constant }) => constant !== neutral).map((one) => plainTerm(one, context));
			return join(terms, (left, right) =>
				context.name(ite(`(${name === "Math.min" ? "<=" : ">="} ${left} ${right})`, left, right), "Int"));
		}

		throw new Unknown(`can't work out \`${name}\``, context.node, "use a range small enough to run every input");
	},
};

const DOUBLE = "(_ FloatingPoint 11 53)";
export const doubleLiteral = (value: number): string => {
	if (Number.isNaN(value)) return "(_ NaN 11 53)";
	const view = new DataView(new ArrayBuffer(8));
	view.setFloat64(0, value);
	const bits = view.getBigUint64(0).toString(2).padStart(64, "0");
	return `(fp #b${bits[0]} #b${bits.slice(1, 12)} #b${bits.slice(12)})`;
};

export const DOUBLES = [
	`(define-fun js-min ((a ${DOUBLE}) (b ${DOUBLE})) ${DOUBLE} (ite (or (fp.isNaN a) (fp.isNaN b)) (_ NaN 11 53) (ite (fp.lt a b) a (ite (fp.lt b a) b (ite (fp.isNegative a) a b)))))`,
	`(define-fun js-max ((a ${DOUBLE}) (b ${DOUBLE})) ${DOUBLE} (ite (or (fp.isNaN a) (fp.isNaN b)) (_ NaN 11 53) (ite (fp.gt a b) a (ite (fp.gt b a) b (ite (fp.isNegative a) b a)))))`,
	`(define-fun js-rem ((a ${DOUBLE}) (b ${DOUBLE})) ${DOUBLE} (ite (or (fp.isNaN a) (fp.isNaN b) (fp.isInfinite a) (fp.isZero b)) (_ NaN 11 53) (ite (or (fp.isInfinite b) (fp.isZero a)) a (let ((r (fp.rem (fp.abs a) (fp.abs b)))) (let ((s (fp.abs (ite (fp.lt r (_ +zero 11 53)) (fp.add RNE r (fp.abs b)) r)))) (ite (fp.isNegative a) (fp.neg s) s))))))`,
	`(define-fun js-whole ((a ${DOUBLE})) Bool (and (not (fp.isNaN a)) (not (fp.isInfinite a)) (fp.eq a (fp.roundToIntegral RTZ a))))`,
	`(define-fun js-safe ((a ${DOUBLE})) Bool (and (js-whole a) (fp.lt (fp.abs a) ${doubleLiteral(2 ** 53)})))`,
];

const ROUND: Record<string, string> = { "Math.ceil": "RTP", "Math.floor": "RTN", "Math.trunc": "RTZ" };
const ARITHMETIC: Record<string, string> = {
	"%": "js-rem",
	"*": "fp.mul RNE",
	"+": "fp.add RNE",
	"-": "fp.sub RNE",
	"/": "fp.div RNE",
};
const FLOAT_COMPARE: Record<string, string> = {
	"<": "fp.lt",
	"<=": "fp.leq",
	"===": "fp.eq",
	">": "fp.gt",
	">=": "fp.geq",
};

export const double: Numbers = {
	sort: DOUBLE,
	constant: (value) => ({ type: "number", term: doubleLiteral(value), constant: value }),
	input: (type, term) => (type === "int" ? `(js-safe ${term})` : "true"),
	plain: (value) => asNumber(value.term),
	negate: (value, context) =>
		value.constant === undefined
			? asNumber(context.name(`(fp.neg ${value.term})`, DOUBLE))
			: double.constant(-value.constant),
	binary(operator, left, right, context) {
		const constants = constantsOf([left, right]);
		if (constants) return fold(double, operator, constants, context);
		if (operator === "**")
			throw new Unknown(
				"can't work out `**` on numbers that aren't whole",
				context.node,
				"JavaScript leaves its rounding to the engine: multiply instead",
			);
		return asNumber(context.name(`(${ARITHMETIC[operator]} ${left.term} ${right.term})`, DOUBLE));
	},
	compare(operator, left, right) {
		const constants = constantsOf([left, right]);
		if (constants) return String(compareConstants(operator, constants[0] ?? 0, constants[1] ?? 0));
		return `(${FLOAT_COMPARE[operator]} ${left.term} ${right.term})`;
	},
	same(left, right, isStrict) {
		const constants = constantsOf([left, right]);
		if (constants) return sameConstants(constants, isStrict);
		const same = `(= ${left.term} ${right.term})`;
		return isStrict ? same : or([same, `(fp.eq ${left.term} ${right.term})`]);
	},
	truthy: (value) =>
		value.constant === undefined
			? not(or([`(fp.isNaN ${value.term})`, `(fp.isZero ${value.term})`]))
			: String(Boolean(value.constant)),
	math(name, values, context) {
		const constants = constantsOf(values);
		if (constants) {
			const result = constantMath(name, constants, context);
			return typeof result === "boolean" ? boolean(String(result)) : double.constant(result);
		}

		const [value] = values as [NumberValue];
		if (name === "Number.isInteger") return boolean(`(js-whole ${value.term})`);
		if (name === "Number.isSafeInteger") return boolean(`(js-safe ${value.term})`);
		if (name === "Math.abs") return asNumber(context.name(`(fp.abs ${value.term})`, DOUBLE));
		if (ROUND[name]) return asNumber(context.name(`(fp.roundToIntegral ${ROUND[name]} ${value.term})`, DOUBLE));
		if (name === "Math.min" || name === "Math.max") {
			const method = name === "Math.min" ? "js-min" : "js-max";
			const terms = values.map(({ term }) => term);
			return join(terms, (left, right) => context.name(`(${method} ${left} ${right})`, DOUBLE));
		}

		throw new Unknown(`can't work out \`${name}\``, context.node, "use a range small enough to run every input");
	},
};

export const bigConstant = (value: bigint): BigIntValue => ({ type: "bigint", term: literal(value), constant: value });

export const bigBinary = (operator: string, left: BigIntValue, right: BigIntValue, context: Context): BigIntValue => {
	const big = (term: string): BigIntValue => ({ type: "bigint", term: context.name(term, "Int") });
	if (operator === "/" || operator === "%") {
		context.need(not(`(= ${right.term} 0)`), "throw", "RangeError: Division by zero");
		return big(operator === "/" ? truncate(left.term, right.term) : remainder(left.term, right.term));
	}

	context.note(BIG);
	if (operator !== "**") return big(`(${operator} ${left.term} ${right.term})`);
	const exponent = right.constant;
	if (exponent === undefined || exponent > 64n)
		throw new Unknown(
			"can't work out `**` unless the power is a small whole number",
			context.node,
			"write the power as a number, as in `n ** 2n`",
		);
	if (exponent < 0n) {
		context.need("false", "throw", "RangeError: Exponent must be non-negative");
		return big(context.fresh("Int"));
	}

	return big(power(left.term, Number(exponent)));
};

export const bigCompare = (operator: string, left: string, right: string): string =>
	`(${COMPARE[operator]} ${left} ${right})`;
