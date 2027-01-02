import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import path from "node:path";
import test from "node:test";
import { setTimeout } from "node:timers/promises";

import { any, assume, bigint, boolean, int, proof } from "../source/index.ts";

type Proof = ReturnType<typeof proof>;

const WORDS: Record<number, string> = { 1: "one", 2: "two", 3: "three" };
const DAYS = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
const RULES = {
	fizz: (n: number): boolean => n % 3 === 0,
	buzz(n: number): boolean {
		return n % 5 === 0;
	},
};
const VOWELS = new Set(["a", "e", "i", "o", "u"]);
const WHOLE = /^-?\d+$/;
const EVERY = /\d/g;
const SHARED = { total: 0, seen: [] as number[] };
const COUNTER = { total: 0, seen: [] as number[] };
const LIMITS = Object.freeze({ low: 1, high: 20, inner: { step: 5 } });

class ValidationError extends Error {
	readonly field: string;
	constructor(message: string, field: string) {
		super(message);
		this.name = "ValidationError";
		this.field = field;
	}
}

class Stack<T> {
	static readonly most = 100;

	static of<U>(...items: U[]): Stack<U> {
		const stack = new Stack<U>();
		for (const item of items) stack.push(item);
		return stack;
	}

	readonly #items: T[] = [];
	size = 0;

	get top(): T | undefined {
		return this.#items.at(-1);
	}

	push(item: T): this {
		if (this.size >= Stack.most) throw new RangeError("full");
		this.#items.push(item);
		this.size += 1;
		return this;
	}

	pop(): T | undefined {
		if (this.#items.length === 0) throw new ValidationError("empty", "items");
		this.size -= 1;
		return this.#items.pop();
	}
}

const parseAge = (text: string): { age: number; isAdult: boolean } => {
	const age = Number(text);
	if (!Number.isInteger(age)) throw new ValidationError("not a number", "age");
	if (age < 0 || age > 150) throw new RangeError(`no: ${age}`);
	return { age, isAdult: age >= 18 };
};

const tryAge = (text: string): { age?: number; isAdult?: boolean; problem?: string } => {
	let attempts = 0;
	try {
		attempts += 1;
		return parseAge(text);
	} catch (error) {
		return { problem: error instanceof ValidationError ? error.field : (error as Error).message };
	} finally {
		attempts += 1;
		assert.equal(attempts, 2);
	}
};

const sizeOf = (n: number): string => {
	let size: string;
	switch (true) {
		case n < 10: {
			size = "small";
			break;
		}

		case n < 100: {
			size = "medium";
			break;
		}

		default: {
			size = "large";
		}
	}

	return size;
};

const countLetters = (text: string): Record<string, number> => {
	const counts: Record<string, number> = {};
	for (const letter of text) counts[letter] = (counts[letter] ?? 0) + 1;
	return counts;
};

const isLeap = (year: number): boolean => (year % 4 === 0 && year % 100 !== 0) || year % 400 === 0;

const change = (shared: { total: number; seen: number[] }, n: number): number => {
	shared.total += n;
	shared.seen.push(n);
	return shared.seen.length;
};

const PRICES = { base: 5, perKilo: 2, free: { from: 100, most: 30 } };

const shipping = (order: { total: number; kilos: number; isMember?: boolean }): { cost: number; reason: string } => {
	const { total, kilos, isMember = false } = order;
	if (kilos <= 0) throw new RangeError("nothing to ship");
	if ((isMember || total >= PRICES.free.from) && kilos <= PRICES.free.most) return { cost: 0, reason: "free" };
	return { cost: PRICES.base + PRICES.perKilo * kilos, reason: kilos > PRICES.free.most ? "heavy" : "normal" };
};

const gradeOf = (score: number): "A" | "B" | "C" | undefined => {
	switch (Math.floor(score / 10)) {
		case 10:
		case 9: {
			return "A";
		}

		case 8: {
			return "B";
		}

		default: {
			return score >= 0 && score < 80 ? "C" : undefined;
		}
	}
};

const pageOf = ({ page, size = 20 }: { page: number; size?: number }): { first: number; last: number } => {
	const first = (page - 1) * size + 1;
	return { first, last: first + size - 1 };
};

const divide = (a: bigint, b: bigint): bigint => {
	if (b < 0n) throw new RangeError("negative");
	return a / b;
};

const tryDivide = (a: bigint, b: bigint): bigint | undefined => {
	try {
		return divide(a, b);
	} catch {
		return undefined;
	}
};

const small = (least: number, most: number): number => {
	const n = any(int);
	assume(n >= least && n <= most);
	return n;
};

const priceOf = async (id: number): Promise<number> => {
	await Promise.resolve();
	if (id === 7) throw new RangeError("no 7");
	return id * 2;
};

const totalOf = async (ids: number[]): Promise<number> => {
	const prices = await Promise.all(ids.map((id) => priceOf(id)));
	return prices.reduce((total, price) => total + price, 0);
};

const safePriceOf = async (id: number): Promise<number> => {
	try {
		return await priceOf(id);
	} catch {
		return 14;
	}
};

const pricesOf = async function* (ids: number[]): AsyncGenerator<number> {
	for (const id of ids) yield priceOf(id);
};

const chunksOf = function* <T>(list: T[], size: number): Generator<T[]> {
	for (let start = 0; start < list.length; start += size) yield list.slice(start, start + size);
};

const naturals = function* (): Generator<number> {
	for (let n = 1; ; n += 1) yield n;
};

const proved: Record<string, Proof> = {
	"try, catch and finally": proof(() => {
		const n = any(int);
		assume(n >= -5 && n <= 200);
		const { age, isAdult, problem } = tryAge(String(n));
		const isOld = n >= 18;
		if (problem === undefined) assert.ok(age === n && isAdult === isOld);
		else assert.ok(n < 0 || n > 150);
	}),
	"errors of your own": proof(() => {
		const n = any(int);
		assume(n >= 151 && n <= 200);
		assert.throws(() => parseAge(String(n)), RangeError);
		assert.throws(() => parseAge(`${n}x`), ValidationError);
		assert.doesNotThrow(() => parseAge("20"));
	}),
	switch: proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 200);
		assert.equal(sizeOf(n) === "large", n >= 100);
	}),
	"a class with private fields, a getter and a static method": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 90);
		const stack = Stack.of(1, n);
		assert.equal(stack.top, n);
		assert.strictEqual(stack.pop(), n);
		assert.deepEqual([stack.size, stack.pop(), stack.size], [1, 1, 0]);
		assert.throws(() => stack.pop(), { field: "items" });
	}),
	"an object that grows": proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 2000);
		const counts = countLetters(String(n));
		assert.equal(
			Object.values(counts).reduce((sum, count) => sum + count, 0),
			String(Math.abs(n)).length,
		);
		for (const letter in counts) assert.ok(Object.hasOwn(counts, letter) && letter in counts);
	}),
	"tables from outside": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 3);
		assert.ok((WORDS[n]?.length ?? 0) >= 3);
		assert.ok((DAYS[n - 1] ?? 0) >= 28);
		assert.ok(RULES.fizz(n * 3) && RULES.buzz(n * 5));
		assert.ok(!VOWELS.has("b"));
		assert.match(String(n), WHOLE);
		assert.equal(String(n * 11).replaceAll(EVERY, ""), "");
		assert.ok(LIMITS.inner.step > n && LIMITS.high > n);
	}),
	dates: proof(() => {
		const year = any(int);
		const month = any(int);
		assume(year >= 1900 && year <= 2100 && month >= 1 && month <= 12);
		const last = new Date(Date.UTC(year, month, 0)).getUTCDate();
		assert.equal(last, month === 2 && isLeap(year) ? 29 : DAYS[month - 1]);
	}),
	"text that goes to JSON and back": proof(() => {
		const n = any(int);
		const isOn = any(boolean);
		assume(n >= 1 && n <= 500);
		const text = JSON.stringify({ id: n, on: isOn });
		assert.deepEqual(JSON.parse(text), { on: isOn, id: n });
		const value = { id: n, tags: isOn ? ["on", `n${n}`] : [], nested: { isOn } };
		assert.deepEqual(structuredClone(value), { ...value });
		assert.notEqual(structuredClone(value), value);
	}),
	"maps, sets, destructuring, spread and optional chaining": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 60);
		const groups = Map.groupBy(
			Array.from({ length: n }, (_, index) => index),
			(one) => one % 3,
		);
		const [first = [], ...others] = groups.values();
		assert.equal(first.length + others.flat().length, n);
		const { 0: zero, ...rest } = { ...[...new Set(first)] };
		assert.equal(zero, 0);
		assert.equal(Object.keys(rest).length, first.length - 1);
		assert.equal(groups.get(7)?.at(0)?.toFixed(2) ?? "none", "none");
	}),
	"a set from outside, without calling it": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 40);
		assert.equal(VOWELS.size + n, 5 + n);
	}),
	"labels, do … while, ??=, delete and typeof": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 40);
		let found: number | undefined;
		outer: for (let i = 1; i <= n; i += 1) {
			for (let j = 1; j <= n; j += 1) {
				if (i * j === n && i >= j) {
					found ??= i;
					break outer;
				}
			}
		}

		assert.ok(found !== undefined && n % found === 0);
		let left = n;
		const seen: { left?: number } = {};
		do {
			left -= 1;
			seen.left = left;
		} while (left > 0);

		assert.equal(seen.left, 0);
		delete seen.left;
		assert.equal(typeof seen.left, "undefined");
	}),
	"recursion over an object": proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 300);
		type Tree = { value: number; next?: Tree };
		const build = (left: number): Tree => (left === 0 ? { value: 0 } : { value: left, next: build(left - 1) });
		const sum = (tree?: Tree): number => (tree ? tree.value + sum(tree.next) : 0);
		assert.ok(sum(build(n)) === (n * (n + 1)) / 2);
	}),
	"an assume inside a try": proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 20);
		try {
			assume(n < 10);
		} catch {
			assert.ok(n < 10);
		}

		assert.ok(n < 10);
	}),
	"async functions": proof(async () => {
		const n = any(int);
		assume(n >= 0 && n <= 50);
		assert.equal(await safePriceOf(n), n * 2);
		assume(n > 7);
		assert.equal(await totalOf([n, n + 1]), 4 * n + 2);
		let total = 0;
		for await (const price of pricesOf([n, n + 1])) total += price;
		assert.equal(total, 4 * n + 2);
		await assert.rejects(priceOf(7), RangeError);
		await assert.doesNotReject(priceOf(n));
	}),
	generators: proof(() => {
		const n = any(int);
		const size = any(int);
		assume(n >= 1 && n <= 20 && size >= 1 && size <= 5);
		const list: number[] = [];
		for (const one of naturals()) {
			if (one > n) break;
			list.push(one);
		}

		assert.equal(list.length, n);
		const chunks = [...chunksOf(list, size)];
		assert.deepEqual(chunks.flat(), list);
		assert.ok(chunks.every((chunk) => chunk.length <= size));
	}),
	"modules of Node that only calculate": proof(() => {
		const n = any(int);
		assume(n >= 1 && n <= 50);
		const file = path.join("files", `${n}.txt`);
		assert.equal(path.basename(file, ".txt"), String(n));
		assert.equal(path.dirname(file) + path.sep, `files${path.sep}`);
		assert.equal(createHash("sha256").update(file).digest("hex").length, 64);
	}),
	"every order: objects, text, defaults and a table": proof(() => {
		const total = any(int);
		const kilos = any(int);
		const isMember = any(boolean);
		assume(total >= 0 && kilos >= 1 && kilos <= 1_000_000_000);
		const { cost, reason } = shipping({ total, kilos, isMember });
		assert.ok(cost === 0 || cost > PRICES.base);
		assert.ok((reason === "free") === (cost === 0));
		assert.ok(reason !== "heavy" || kilos > 30);
		assert.ok(shipping({ total, kilos }).cost >= cost);
	}),
	"every score: a switch": proof(() => {
		const score = any(int);
		const grade = gradeOf(score);
		assert.ok((grade === "A") === (score >= 90 && score < 110));
		assert.ok((grade === undefined) === (score < 0 || score >= 110));
	}),
	"every page: destructured parameters": proof(() => {
		const page = any(int);
		assume(page >= 1 && page <= 1e12);
		const { first, last } = pageOf({ page });
		assert.ok(pageOf({ page, size: 1 }).last === page);
		const next = pageOf({ page: page + 1 });
		assert.ok(last - first === 19 && next.first === last + 1);
	}),
	"every bigint: try and catch": proof(() => {
		const a = any(bigint);
		const b = any(bigint);
		const result = tryDivide(a, b);
		assert.ok((result === undefined) === b <= 0n);
		if (result !== undefined && a >= 0n) assert.ok(result <= a);
	}),
	"every number of rounds: do … while": proof(() => {
		const n = any(int);
		assume(n >= 1);
		let left = n;
		let rounds = 0;
		do {
			left -= 1;
			rounds += 1;
		} while (left > 0);

		assert.ok(rounds === n);
	}),
};
for (const [name, one] of Object.entries(proved)) await test(name, one);

const wrong: Record<string, [Proof, RegExp]> = {
	"a wrong switch": [
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= 200);
			assert.equal(sizeOf(n) === "large", n > 100);
		}),
		/^not true for n = 100: it's true, not false/,
	],
	"an error that nobody catches": [
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= 200);
			const { age } = parseAge(String(n));
			assert.ok(age === n);
		}),
		/^throws RangeError: no: 151 for n = 151[^]*throw new RangeError/,
	],
	"an error of another kind": [
		proof(() => {
			const n = any(int);
			assume(n >= 140 && n <= 200);
			assert.throws(() => parseAge(String(n)), RangeError);
		}),
		/^not true for n = 140: Missing expected exception/,
	],
	"an assertion that a try hides": [
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= 200);
			try {
				assert.ok(n < 100);
			} catch {
				assert.ok(n >= 100);
			}
		}),
		/^I don't know: this assertion fails for n = 100, but a `try` or another assertion hides it[^]*assert\.ok\(n < 100\)/,
	],
	"an assertion that another one hides": [
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= 200);
			assert.throws(() => {
				assert.ok(n < 0);
			});
		}),
		/^I don't know: this assertion fails for n = 0, but/,
	],
	"something outside that the proof changes": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 5);
			assert.ok(change(SHARED, n) >= 1);
		}),
		/^I don't know: something changes `SHARED`, which is outside the proof/,
	],
	"something outside that changes, and a try that hides an error": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 5);
			let isNew = true;
			try {
				isNew = change(COUNTER, n) === 1;
				throw new Error("never mind");
			} catch {
				assert.ok(isNew || n > 1);
			}
		}),
		/^I don't know: something changes `COUNTER`, which is outside the proof/,
	],
	"a regular expression that remembers where it was": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 5);
			assert.ok(EVERY.test(String(n)) || n > 1);
		}),
		/^I don't know: something changes `EVERY`, which is outside the proof/,
	],
	"the time": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 5);
			assert.ok(new Date().getFullYear() > n);
		}),
		/^I don't know: can't read `new Date\(\)` without a date[^]*it changes every time/,
	],
	"calls that go too deep, in a try": [
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= 100_000 - 2);
			const count = (left: number): number => (left === 0 ? 0 : 1 + count(left - 1));
			const safe = (): number => {
				try {
					return count(n * 10);
				} catch {
					return n * 10;
				}
			};

			assume(n % 5000 === 0);
			assert.ok(safe() === n * 10);
		}),
		/^I don't know: calls itself more than 1,000 deep for n = 5000/,
	],
	"a way around the rules through a hidden name": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 5);
			const key = ["construct", "or"].join("");
			const box = { n } as unknown as Record<string, Record<string, (code: string) => () => number>>;
			const now = box[key]![key]!("return Date.now()");
			assert.ok(now() > n);
		}),
		/^I don't know: can't read this: the `\[…\]` takes/,
	],
	"an async function that rejects": [
		proof(async () => {
			const n = any(int);
			assume(n >= 1 && n <= 50);
			assert.equal(await priceOf(n), n * 2);
		}),
		/^throws RangeError: no 7 for n = 7/,
	],
	"a promise that should reject": [
		proof(async () => {
			const n = any(int);
			assume(n >= 6 && n <= 7);
			await assert.rejects(priceOf(n), RangeError);
		}),
		/^not true for n = 6: Missing expected rejection/,
	],
	"an async function in a large range": [
		proof(async () => {
			const n = any(int);
			assume(n >= 8);
			assert.ok((await priceOf(n)) === n * 2 || n > 1e9);
		}),
		/^I don't know: can't read an `async` function with so many inputs/,
	],
	"the end of a file's name": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 50);
			assert.ok(path.extname(`a.${n}`) !== ".33");
		}),
		/^not true for n = 33/,
	],
	"a timer": [
		proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 5);
			const later = async (): Promise<void> => {
				await setTimeout(n);
			};

			assert.ok(typeof later === "function");
		}),
		/^I don't know: can't read `setTimeout` from `node:timers\/promises`/,
	],
	"an order that no sample has": [
		proof(() => {
			const total = any(int);
			const kilos = any(int);
			assume(total >= 0 && kilos >= 1);
			const { cost } = shipping({ total, kilos });
			assert.ok(cost !== 24_691_363);
		}),
		/^not true for total = \d+, kilos = 12345679\b/,
	],
	"an error that a catch turns into the wrong value": [
		proof(() => {
			const a = any(bigint);
			const b = any(bigint);
			assume(b !== 0n && b > -1_000_000_000n);
			assert.ok(tryDivide(a, b) !== undefined || b !== -123_456_789n);
		}),
		/^not true for a = -?\d+n, b = -123456789n/,
	],
	"a switch with a case that no sample has": [
		proof(() => {
			const n = any(int);
			let kind: string;
			switch (n * 3) {
				case 3_703_703_670_369: {
					kind = "rare";
					break;
				}

				default: {
					kind = "normal";
				}
			}

			assert.ok(kind === "normal");
		}),
		/^not true for n = 1234567890123/,
	],
	"an assertion in a try that only fails for one input": [
		proof(() => {
			const n = any(int);
			try {
				assert.ok(n * 3 !== 3_703_703_670_369);
			} catch {
				assert.ok(n > 5);
			}
		}),
		/^I don't know: this assertion fails for n = 1234567890123, but/,
	],
	"more inputs than it can run": [
		proof(() => {
			const n = small(1, 1_000_000);
			assert.ok(sizeOf(n).length > 0);
		}),
		/^I don't know: /,
	],
};
for (const [name, [one, message]] of Object.entries(wrong)) {
	await test(`isn't proved: ${name}`, async () => {
		await assert.rejects(one(), (error: Error) => {
			assert.match(error.message, message);
			return true;
		});
	});
}
