import assert from "node:assert/strict";
import test from "node:test";
import { compileFunction } from "node:vm";

import { double, doubleLiteral, whole, type Numbers } from "../source/model.ts";
import { and, implies, literal } from "../source/terms.ts";
import { open } from "../source/z3.ts";

import { follow, load, proofsIn } from "./fixtures/symbolic.ts";

import type { Claim } from "../source/execute.ts";

const ROUNDS = 10_000;
const BATCH = 500;
const URL = "file:///language.js";

type Kind = "bigint" | "boolean" | "int" | "number";

const SNIPPETS: [name: string, kinds: [Kind, Kind], code: string][] = [
	["&& and || on numbers", ["int", "int"], "const r = (a && b) || (b && a); return r;"],
	["&& and || on fractions", ["number", "number"], "return (a && b) || (b && a);"],
	["! on numbers", ["int", "int"], "return !a === !b;"],
	["! on fractions", ["number", "number"], "return !a === !b;"],
	["! on bigints", ["bigint", "bigint"], "return !a || !!b;"],
	["?? on numbers", ["int", "boolean"], "const empty = b ? undefined : a; return empty ?? 7;"],
	["?:", ["int", "int"], "return a > b ? a : b;"],
	["?: on fractions", ["number", "number"], "return a > b ? a : b;"],
	[
		"if, else and early returns",
		["int", "int"],
		"if (a > b) { if (b > 0) return 1; } else if (a === b) return 2; else { return -a; } return 3;",
	],
	["let, += and ++", ["int", "int"], "let x = a; x += b; x++; ++x; x--; return x - b;"],
	[
		"the value of x++ and ++x",
		["int", "int"],
		"let x = a; const y = x++ - ++x; let z = b; const w = z-- - --z; return y + w;",
	],
	["swaps", ["int", "int"], "let [x, y] = [a, b]; [x, y] = [y, x]; if (x > y) [x, y] = [y, x]; return y > x ? x : y;"],
	["% in a swap", ["bigint", "bigint"], "let [x, y] = [a, b]; if (y !== 0n) [x, y] = [y, x % y]; return x - y;"],
	["unary + and -", ["int", "boolean"], "return -a + +b;"],
	["unary - on fractions", ["number", "boolean"], "return -a + +b;"],
	["booleans as numbers", ["boolean", "boolean"], "return (a + b) * 3 - b;"],
	["comparing booleans", ["boolean", "int"], "return a < b || a >= b;"],
	["== on different types", ["int", "bigint"], "return a == b;"],
	["== with undefined", ["int", "boolean"], "const x = b ? undefined : null; return x == null && x != a && x !== a;"],
	["=== on different types", ["int", "bigint"], "return a === b || a !== b;"],
	["comparing numbers and bigints", ["int", "bigint"], "return a < b ? 1 : a > b ? 2 : 3;"],
	["-= , *= and %=", ["int", "int"], "let x = a; x -= b; if (x !== 0) x %= x; x *= 2; return x + b;"],
	["bigints that divide by zero", ["bigint", "bigint"], "return a / b + a % b;"],
	["-bigint", ["bigint", "bigint"], "return -(a - -b);"],
	[
		"switch, with cases that fall through",
		["int", "int"],
		"let r = 0; switch (a) { case 1: r += 1; case b: r += 2; break; default: r += 4; case 3: { r += 8; break; } case 2: return 16; } return r;",
	],
	[
		"switch on a boolean, in a loop",
		["int", "boolean"],
		"let r = 0; for (let i = 0; i < 3; i += 1) { switch (true) { case a < i: continue; case b: r += i; break; case a > 5: continue; } r += 10; } return r;",
	],
	[
		"switch on text",
		["int", "int"],
		"const name = a > b ? 'more' : a < b ? 'less' : 'same'; switch (name) { case 'more': return 1; case 'less': return 2; } return name === 'same' ? 3 : 4;",
	],
	[
		"names that only some cases set",
		["int", "int"],
		"switch (a) { case 0: let x = b; return x; case 1: x = 2; return x; default: return 5; }",
	],
	[
		"do … while",
		["int", "int"],
		"let i = 0; let r = a; do { i += 1; if (i === 2) continue; if (r > b) r -= 7; r += i; } while (i < 4); return r * 10 + i;",
	],
	[
		"??=, ||= and &&=",
		["int", "boolean"],
		"let x = b ? undefined : a; x ??= 7; let y = a; y ||= 3; let z = a; z &&= x + y; return x + y * 2 + z;",
	],
	[
		"typeof",
		["int", "bigint"],
		"let x; const y = a > 0 ? b : x; return (typeof y === 'bigint' ? 1 : 0) + (typeof a === 'number' ? 2 : 0) + (typeof x === 'undefined' ? 4 : 0) + (typeof {} === typeof null ? 8 : 0);",
	],
	[
		"text",
		["int", "int"],
		"const x = a > b ? 'a' : ''; return (x ? 1 : 2) + (x === 'a' ? 4 : 8) + (x == null ? 16 : 32) + (x !== 5 ? 64 : 0);",
	],
	[
		"objects",
		["int", "int"],
		"const box = { low: a, inner: { high: b }, 'odd': a % 7, low: a + 1 }; const copy = { ...box, inner: { ...box.inner, more: 1 }, ...undefined }; return copy.low + copy.inner.high * 3 + copy.odd + copy.inner.more + (copy.none === undefined ? 5 : 0);",
	],
	[
		"one of two objects",
		["int", "int"],
		"const divide = (x, y) => (y === 0 ? { ok: false } : { ok: true, rest: x % y }); const { ok, rest = 9 } = divide(a, b); return ok ? rest : rest + 100;",
	],
	[
		"destructuring, nested and with defaults",
		["int", "int"],
		"const add = ({ x, y: { z = 4, w } = { w: 2 } }, [first, , third = first] = [1, 2]) => x + z * 2 + w * 3 + first + third; return add({ x: a, y: { w: b } }) + add({ x: b }, [a, 0, b]);",
	],
	[
		"a default that reads a later name",
		["int", "int"],
		"const { x = y, y } = { x: a > b ? 1 : undefined, y: a }; return x + y;",
	],
	["a property of nothing", ["int", "int"], "const box = a > b ? { x: a } : undefined; return box.x;"],
	["nothing to destructure", ["int", "int"], "const box = a > b ? { x: a } : null; const { x } = box; return x;"],
	[
		"try and catch",
		["int", "int"],
		"let r = 0; try { r += 1; if (a > b) throw new RangeError('no'); r += 2; } catch { r += 4; } return r;",
	],
	[
		"errors that come from functions",
		["bigint", "bigint"],
		"let calls = 0n; const divide = (x, y) => { calls += 1n; if (x === 5n) throw new Error('five'); return x / y; }; const safe = (x, y) => { try { return divide(x, y) + divide(y, x); } catch { return calls * 100n; } }; return safe(a, b) + safe(b, 1n) + calls;",
	],
	[
		"try inside try, and in a loop",
		["int", "int"],
		"let r = 0; for (let i = 0; i < 3; i += 1) { try { try { if (a === i) throw 1; r += 1; } catch { r += 10; if (b === i) throw 2; } if (b > 5) throw b; } catch (error) { r += 100; continue; } r += 1000; } return r;",
	],
	[
		"an error in catch",
		["int", "int"],
		"try { if (a > b) throw 1; return 1; } catch { if (a > 5) throw new TypeError('again'); return 2; }",
	],
	["throw", ["int", "int"], "if (a > b) throw new RangeError(`no ${a}`); return b - a;"],
	[
		"functions inside functions",
		["int", "int"],
		"let calls = 0; const more = (x) => { calls += 1; return x + calls; }; return more(a) - more(b) + calls;",
	],
	[
		"missing parameters",
		["int", "int"],
		"const f = (x, y = x + 1, z = 5) => x - y + z; return f(a) + f(a, b) + f(b, undefined, a);",
	],
	["functions as values", ["int", "int"], "const twice = (f, x) => f(f(x)); return twice((x) => x + b, a);"],
	["a comma", ["int", "int"], "let x = 0; const y = (x = a, x - b); return x === a ? y : 0;"],
	[
		"a loop with a fixed length",
		["int", "int"],
		"let x = 0; for (let i = 0; i < 5; i += 1) { if (i === 2) continue; if (i === 4) break; x += a > b ? i : 1; } return x;",
	],
	[
		"a while loop with a fixed length",
		["bigint", "boolean"],
		"let x = a; let i = 3; while (i > 0) { i -= 1; if (b) x = -x; x += 1n; } return x;",
	],
	["Math on booleans and missing values", ["boolean", "int"], "return Math.max(a, 0) + Math.abs(b) - Math.min(b, a);"],
	[
		"Math.floor of a division",
		["int", "int"],
		"return b === 0 ? 0 : Math.floor(a / b) + Math.ceil(a / b) - Math.trunc(a / b);",
	],
	[
		"undefined from a function",
		["int", "int"],
		"const f = (x) => { if (x > 0) return x; }; const r = f(a); return r === undefined ? b : r;",
	],
	["NaN and Infinity", ["number", "number"], "return a === a && b < Infinity && b > -Infinity && !(NaN === NaN);"],
	["% on fractions", ["number", "number"], "return (a % b) - (b % a);"],
];

const AWKWARD = [
	0,
	-0,
	1,
	-1,
	2,
	-2,
	3,
	5,
	6,
	7,
	10,
	2 ** 31,
	2 ** 32,
	2 ** 52,
	2 ** 53 - 1,
	-(2 ** 53 - 1),
	94_906_266,
];
const FRACTIONS = [
	...AWKWARD,
	0.5,
	-0.5,
	1.5,
	0.1,
	0.2,
	Number.NaN,
	Number.POSITIVE_INFINITY,
	Number.NEGATIVE_INFINITY,
	2 ** 53,
	Number.MAX_VALUE,
	Number.MIN_VALUE,
	-Number.MIN_VALUE,
	1e21,
];
let seed = 7;
const random = (): number => {
	seed = (seed * 48_271) % 2_147_483_647;
	return seed / 2_147_483_647;
};

const pick = <T>(values: readonly T[]): T => values[Math.floor(random() * values.length)] as T;
const valueFor = (kind: Kind): unknown => {
	if (kind === "boolean") return random() < 0.5;
	const near = Math.floor(random() * 40) - 20;
	if (kind === "bigint")
		return random() < 0.6 ? BigInt(near) : BigInt(pick(AWKWARD)) * BigInt(pick(AWKWARD)) * BigInt(near);
	if (kind === "int")
		return (
			random() < 0.4
				? pick(AWKWARD)
				: random() < 0.5
					? near
					: Math.floor((random() - 0.5) * 2 ** 53)
		);
	return (
		random() < 0.4
			? pick(FRACTIONS)
			: random() < 0.5
				? near / 4
				: (random() - 0.5) * 2 ** Math.floor(random() * 70)
	);
};

const termFor = (value: unknown, numbers: Numbers): string => {
	if (typeof value === "boolean") return String(value);
	return typeof value === "bigint" || numbers === whole ? literal(value as bigint) : doubleLiteral(value as number);
};

const typeOf = (kind: Kind, numbers: Numbers): string =>
	kind === "boolean"
		? "Bool"
		: kind === "bigint"
			? "Int"
			: numbers.sort;

for (const [name, kinds, code] of SNIPPETS) {
	const ways: [string, Numbers][]
		= kinds.includes("number")
			? [["doubles", double]]
			: kinds.every((kind) => kind === "int" || kind === "boolean")
				? [
					["whole numbers", whole],
					["doubles", double],
				]
				: [["whole numbers", whole]];
	for (const [way, numbers] of ways) {
		await test(`${name}, as ${way}`, async () => {
			const real = compileFunction(code, ["a", "b"]) as (a: unknown, b: unknown) => unknown;
			const isUsable = (value: unknown): boolean =>
				typeof value !== "number" || numbers === double || Number.isSafeInteger(value);
			const sample = (isRight: boolean) => {
				const inputs = kinds.map((kind) => valueFor(kind));
				let result: unknown;
				let threw = false;
				try {
					result = real(...(inputs as [unknown, unknown]));
				} catch {
					threw = true;
				}

				const changed
					= typeof result === "boolean"
						? !result
						: typeof result === "bigint"
							? result + 1n
							: (result as number) + 1;
				return {
					inputs,
					threw,
					claimed: isRight ? result : changed,
					passes:
						!threw
						&& (isRight
							|| Object.is(changed, result)
							|| (Number.isNaN(changed) && Number.isNaN(result))
							|| changed === result),
				};
			};

			const samples: ReturnType<typeof sample>[] = [];
			while (samples.length < ROUNDS) {
				const one = sample(samples.length % 2 === 0);
				if ([...one.inputs, one.threw ? 0 : one.claimed].every((value) => isUsable(value))) samples.push(one);
			}

			const types = new Set(samples.filter(({ threw }) => !threw).map(({ claimed }) => typeof claimed));
			assert.equal(types.size, 1);
			const [type] = types;
			const kind: Kind
				= type === "number"
					? numbers === double
						? "number"
						: "int"
					: (type as Kind);
			const text = `import assert from "node:assert/strict";
import { any, bigint, boolean, int, number, proof } from "${new globalThis.URL("../source/index.js", import.meta.url).href}";
const snippet = (a, b) => { ${code} };
proof(() => {
	const a = any(${kinds[0]});
	const b = any(${kinds[1]});
	const c = any(${kind});
	const r = snippet(a, b);
	assert.ok(r === c || (r !== r && c !== c));
});`;
			const solver = await open();
			try {
				const [place] = proofsIn(URL, text);
				assert.ok(place);
				const loaded = load(URL, text);
				const definitions: string[] = [];
				const declare = solver.declare.bind(solver);
				solver.declare = (line) => {
					definitions.push(line);
					declare(line);
				};

				const executor = await follow(loaded, place, solver, numbers, false);
				solver.declare = declare;
				const parameters = executor.inputs
					.map((input, index) => `(${input} ${typeOf([...kinds, kind][index] ?? "int", numbers)})`)
					.join(" ");
				const names = new Set(
					definitions.map((line) => /^\(define-fun (t\d+) /.exec(line)?.[1]).filter((one) => one !== undefined),
				);
				const call = (term: string, values: readonly string[]): string =>
					term.replaceAll(/\bt\d+\b/g, (token) => (names.has(token) ? `(${token}x ${values.join(" ")})` : token));
				for (const line of definitions) {
					const [, term, rest = ""] = /^\(define-fun (t\d+) \(\) (.*)$/.exec(line) ?? [];
					if (term) solver.declare(`(define-fun ${term}x (${parameters}) ${call(rest, executor.inputs)}`);
				}

				const holds = (claims: Claim[]): string => and(claims.map(({ facts, goal }) => implies(and(facts), goal)));
				solver.declare(
					`(define-fun fits (${parameters}) Bool ${call(holds(executor.claims.filter((claim) => claim.kind === "whole")), executor.inputs)})`,
				);
				solver.declare(`(define-fun passes (${parameters}) Bool ${call(holds(executor.claims), executor.inputs)})`);
				const terms = samples.map(({ inputs, claimed, threw, passes }) => {
					const values = [
						...inputs,
						threw
							? kind === "boolean"
								? false
								: kind === "bigint"
									? 0n
									: 0
							: claimed,
					];
					const args = values.map((value) => termFor(value, numbers)).join(" ");
					return {
						text: `${inputs.join(", ")} gives ${String(claimed)}: ${passes}`,
						term: passes ? `(=> (fits ${args}) (passes ${args}))` : `(not (passes ${args}))`,
					};
				});
				for (let start = 0; start < terms.length; start += BATCH) {
					const batch = terms.slice(start, start + BATCH);
					const { answer, reason } = await solver.solve([`(not ${and(batch.map(({ term }) => term))})`], {
						steps: 2 ** 31,
						fresh: true,
					});
					if (answer === "unsat") continue;
					for (const { text: line, term } of batch) {
						const one = await solver.solve([`(not ${term})`], { steps: 2 ** 31, fresh: true });
						assert.equal(one.answer, "unsat", `${line} ${reason}`);
					}
				}
			} finally {
				solver.stop();
			}
		});
	}
}
