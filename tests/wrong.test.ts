import loose from "node:assert";
import assert from "node:assert/strict";
import test from "node:test";

import { any, assume, bigint, boolean, int, number, proof } from "../source/index.ts";
import { double, whole } from "../source/model.ts";
import { open } from "../source/z3.ts";

import clampPage from "./fixtures/clamp-page.ts";
import { follow, load, proofsIn } from "./fixtures/symbolic.ts";

const sumTo = (n: number): number => {
	let sum = 0;
	for (let i = 1; i <= n; i += 1) sum += i;
	return sum;
};

const gcd = (a: number, b: number): number => {
	let [x, y] = [a, b];
	while (y !== 0) [x, y] = [y, x % y];
	return x;
};

const factorial = (n: bigint): bigint => (n === 0n ? 1n : n * factorial(n - 1n));
const count = (n: number): number => (n === 0 ? 0 : 1 + count(n - 1));
const spin = (n: number): number => (n > 1_234_567_890 ? spin(n) : n);
const sign = (n: number): number | undefined => {
	if (n > 0) return 1;
	if (n < 0) return -1;
	return undefined;
};

const LIMIT = 1_000_000;

const wrong = {
	"a page past the last one": proof(() => {
		const page = any(int);
		const pages = any(int);
		const shown = clampPage(page, pages);
		assert.ok(shown <= pages);
	}),
	"whole numbers never run out": proof(() => {
		const n = any(int);
		assert.ok(n + 1 > n);
		assert.ok(n + 2 > n + 1);
	}),
	"every number is less than the next": proof(() => {
		const x = any(number);
		assert.ok(x < x + 1);
	}),
	"every number equals itself": proof(() => {
		const x = any(number);
		assert.ok(x === x);
	}),
	"dividing by 1 leaves 0": proof(() => {
		const n = any(int);
		assert.equal(n % 1, 0);
	}),
	"a rare -0 is 0": proof(() => {
		const n = any(int);
		assert.equal(n * 3 === 3_703_703_673 ? -0 : 0, 0);
	}),
	"a rare NaN isn't NaN": proof(() => {
		const n = any(int);
		loose.notEqual(n * 3 === 3_703_703_673 ? Number.NaN : 1, Number.NaN);
	}),
	"adding can be undone": proof(() => {
		const a = any(number);
		const b = any(number);
		assume(a > -1e300 && a < 1e300 && b > -1e300 && b < 1e300);
		assert.ok(a + b - b === a);
	}),
	"adding whole numbers can be undone": proof(() => {
		const a = any(int);
		const b = any(int);
		assert.ok(a + b - b === a);
	}),
	"multiplying can be undone": proof(() => {
		const a = any(int);
		const b = any(int);
		assume(b !== 0);
		assert.ok((a * b) / b === a);
	}),
	"dividing can be undone": proof(() => {
		const a = any(int);
		const b = any(int);
		assume(b >= 1 && b <= 100_000);
		assume(a >= 1 && a <= 100_000);
		assert.ok((a / b) * b === a);
	}),
	"remainders are never negative": proof(() => {
		const a = any(int);
		const b = any(int);
		assume(b > 0);
		assert.ok(a % b >= 0);
	}),
	"remainders follow the divisor": proof(() => {
		const a = any(int);
		const b = any(int);
		assume(a > 0);
		assume(b < 0);
		assert.ok(a % b <= 0);
	}),
	"a remainder of bigints is never negative": proof(() => {
		const a = any(bigint);
		assert.ok(a % 7n >= 0n);
	}),
	"dividing bigints rounds down": proof(() => {
		const a = any(bigint);
		assert.ok((a / 2n) * 2n <= a);
	}),
	"bigints divide by anything": proof(() => {
		const a = any(bigint);
		const b = any(bigint);
		assert.ok((a / b) * b + (a % b) === a);
	}),
	"numbers and bigints mix": proof(() => {
		const a = any(bigint);
		const b = any(boolean);
		const c = b ? a : 1;
		assert.ok((c as number) + 1 !== 0);
	}),
	"odd squares are even": proof(() => {
		const a = any(bigint);
		assume(a % 2n === 1n);
		assert.ok((a * a) % 2n === 0n);
	}),
	"squares grow": proof(() => {
		const a = any(bigint);
		assert.ok(a * a > a);
	}),
	"a wrong square": proof(() => {
		const a = any(bigint);
		const b = any(bigint);
		assert.ok((a + b) ** 2n === a ** 2n + b ** 2n);
	}),
	"almost pythagoras": proof(() => {
		const a = any(bigint);
		const b = any(bigint);
		const c = any(bigint);
		assume((a + b) ** 2n === a * b + c ** 2n);
		assert.ok(a ** 2n + b ** 2n === c ** 2n);
	}),
	"no square is one less than a product": proof(() => {
		const a = any(bigint);
		const b = any(bigint);
		assume(a > 1n && b > 1n);
		assert.ok(a * a !== 61n * b * b + 1n);
	}),
	"min and max the wrong way around": proof(() => {
		const a = any(number);
		const b = any(number);
		assume(a === a && b === b);
		assert.ok(Math.min(a, b) >= Math.max(a, b));
	}),
	"max ignores NaN": proof(() => {
		const a = any(number);
		assert.ok(Math.max(a, 0) >= 0);
	}),
	"half of a whole number is whole": proof(() => {
		const n = any(int);
		assert.ok(Math.floor(n / 2) * 2 === n);
	}),
	"floor and trunc are the same": proof(() => {
		const n = any(int);
		assert.ok(Math.floor(n / 3) === Math.trunc(n / 3));
	}),
	"ceil is floor plus one": proof(() => {
		const n = any(int);
		assume(n > 0);
		assert.ok(Math.ceil(n / 5) === Math.floor(n / 5) + 1);
	}),
	"abs of a fraction is at least one": proof(() => {
		const x = any(number);
		assume(x !== 0);
		assert.ok(Math.abs(x) >= 1);
	}),
	"tenths add up": proof(() => {
		const n = any(int);
		assume(n >= LIMIT);
		assert.ok(n - n + 0.1 + 0.2 === 0.3);
	}),
	"a sum is the wrong formula": proof(() => {
		const n = any(int);
		assume(n >= 1);
		assume(n <= LIMIT);
		assert.ok(sumTo(n) === (n * (n - 1)) / 2);
	}),
	"a sum is right, except once": proof(() => {
		const n = any(int);
		assume(n >= 1);
		assume(n <= LIMIT);
		assert.ok(sumTo(n) === (n * (n + 1)) / 2 && n !== 777_777);
	}),
	"a sum without a limit": proof(() => {
		const n = any(int);
		assume(n >= 1);
		assert.ok(sumTo(n) === (n * (n + 1)) / 2);
	}),
	"a sum from a negative number": proof(() => {
		const n = any(int);
		assume(n <= LIMIT);
		assert.ok(sumTo(n) === (n * (n + 1)) / 2);
	}),
	"gcd is more than one": proof(() => {
		const a = any(int);
		const b = any(int);
		assume(a >= 1 && a <= LIMIT);
		assume(b >= 1 && b <= LIMIT);
		assert.ok(gcd(a, b) > 1);
	}),
	"gcd is at least one, also for zeros": proof(() => {
		const a = any(int);
		const b = any(int);
		assume(a >= 0 && a <= LIMIT);
		assume(b >= 0 && b <= LIMIT);
		assert.ok(gcd(a, b) >= 1);
	}),
	"a loop that never ends": proof(() => {
		const n = any(int);
		let x = n;
		while (x !== 0) x = Math.max(x, n);
		assert.ok(x === 0);
	}),
	"a loop that ends for some": proof(() => {
		const n = any(int);
		assume(n >= 0);
		let x = n;
		while (x !== 0) x -= 2;
		assert.ok(x === 0);
	}),
	"a loop that stops shrinking": proof(() => {
		const n = any(int);
		assume(n >= 0);
		let x = n;
		while (x > 0) x = Math.ceil(x / 2);
		assert.ok(x === 0);
	}),
	"a test that grows": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= LIMIT);
		let x = n;
		while ((x += 2) > 0) x -= 1;
		assert.ok(x > 5);
	}),
	"a loop with a break that's off by one": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= LIMIT);
		let i = 0;
		while (!(i >= n)) {
			i += 2;
		}

		assert.ok(i === n);
	}),
	"a loop that skips": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= LIMIT);
		let seen = 0;
		for (let i = 0; i < n; i += 1) {
			if (i === 500_000) continue;
			seen += 1;
		}

		assert.ok(seen === n);
	}),
	"a flag that stays down": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= LIMIT);
		let isFound = false;
		for (let i = 0; i < n; i += 1) if (i === 900_000) isFound = true;
		assert.ok(!isFound);
	}),
	"a loop that changes what it compares to": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= LIMIT);
		let end = n;
		let i = 0;
		while (i < end) {
			i += 1;
			end += 1;
		}

		assert.ok(i === n);
	}),
	"a closure in a loop": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= LIMIT);
		let hits = 0;
		const hit = (): void => {
			hits += 1;
		};

		for (let i = 0; i < n; i += 1) hit();
		assert.ok(hits === 0);
	}),
	"a nested loop with the wrong total": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 1000);
		const m = any(int);
		assume(m >= 1 && m <= 1000);
		let total = 0;
		for (let i = 0; i < n; i += 1) for (let j = 0; j < m; j += 1) total += 1;
		assert.ok(total === n * m - 1 || n * m < 999_999);
	}),
	"recursion that never stops": proof(() => {
		const n = any(int);
		assert.ok(count(n) === n);
	}),
	"recursion that stops too late": proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 900_000);
		assert.ok(count(n) === n);
	}),
	"recursion that is stuck for big numbers": proof(() => {
		const n = any(int);
		assert.ok(spin(n) === n);
	}),
	"a factorial that is off": proof(() => {
		const n = any(bigint);
		const k = any(bigint);
		assume(n >= 0n && n <= 900n);
		assume(k >= 1n);
		assert.ok(factorial(n) * k > n);
	}),
	"a missing return": proof(() => {
		const n = any(int);
		assert.ok(sign(n) !== undefined);
	}),
	"a throw that is hard to reach": proof(() => {
		const n = any(int);
		if (n * 2 === 246_913_578) throw new Error("found");
		assert.ok(n <= Number.MAX_SAFE_INTEGER);
	}),
	"an assertion before the assume": proof(() => {
		const n = any(int);
		assert.ok(n !== 123_456_789);
		assume(n > 200_000_000);
	}),
	"an assertion that some inputs skip": proof(() => {
		const n = any(int);
		if (n > 77_777_777) return;
		assert.ok(n <= 77_777_777);
	}),
	"an assertion that no input reaches": proof(() => {
		const n = any(int);
		assert.ok(n <= Number.MAX_SAFE_INTEGER);
		if (n > Number.MAX_SAFE_INTEGER) assert.ok(n === 0);
	}),
	"an assume that leaves nothing": proof(() => {
		const n = any(int);
		assume(n * n < 0);
		assert.ok(n === 5);
	}),
	"booleans are all true": proof(() => {
		const a = any(boolean);
		const n = any(int);
		assert.ok(a || n !== 31_415_926);
	}),
	"minus zero is less than zero": proof(() => {
		const x = any(number);
		assume(x === 0);
		assert.ok(1 / x > 0);
	}),
	"a default that's used after a loop changed the type": proof(() => {
		const n = any(int);
		assume(n >= 0);
		let last: null | undefined = null;
		for (let i = 0; i < n % 40_001; i += 1) last = undefined;
		const fall = (_ = 1 / (n - 493_812_346)): boolean => _ !== Number.POSITIVE_INFINITY;
		assert.ok(fall(last as undefined));
	}),
	"2^53 is a whole number that int covers": proof(() => {
		const n = any(int);
		assert.ok(n + 1 - 1 === n && n < 9_007_199_254_740_991);
	}),
};

const names = Object.keys(wrong) as (keyof typeof wrong)[];

await test("there are enough of them", () => {
	assert.ok(names.length >= 50);
});

for (const name of names) {
	await test(`isn't proved: ${name}`, async () => {
		await assert.rejects(
			wrong[name](),
			/^Error: (?:not true for|throws|never ends for|checks nothing|no input reaches|I don't know)/,
		);
	});
}

const loaded = load(import.meta.url);
const places = proofsIn(import.meta.url, loaded.files[import.meta.url] ?? "");

for (const [index, name] of names.entries()) {
	await test(`isn't proved without trying values: ${name}`, async () => {
		const place = places[index];
		assert.ok(place);
		for (const [numbers, unroll] of [
			[whole, false],
			[whole, true],
			[double, false],
		] as const) {
			const solver = await open();
			try {
				const { claims, inputs } = await follow(loaded, place, solver, numbers, unroll);
				let isProved = true;
				const fresh = numbers === double;
				for (const { facts, goal } of claims) {
					const { answer } = await solver.solve([...facts, `(not ${goal})`], { steps: 1_000_000, fresh });
					isProved = answer === "unsat";
					if (!isProved) break;
				}

				if (isProved) {
					const facts = claims.find(({ kind }) => kind === "assert")?.facts ?? ["false"];
					const { answer } = await solver.solve(facts, { values: inputs, fresh });
					isProved = answer !== "unsat";
				}

				if (isProved && name === "an assertion that no input reaches") continue;
				assert.ok(!isProved);
			} catch (error) {
				if ((error as Error).constructor.name !== "Unknown") throw error;
			} finally {
				solver.stop();
			}
		}
	});
}
