# @iamnapo/qed

> Tests check the inputs you thought of. This checks all of them.

[![build](https://badges.iamnapo.me/ci/iamnapo/qed)](https://github.com/iamnapo/qed/actions) [![npm](https://badges.iamnapo.me/npm/@iamnapo/qed)](https://www.npmjs.com/package/@iamnapo/qed)

With qed, you write a test as a rule about your JavaScript or TypeScript code, and qed tries to prove it. You get back a proof that the rule holds for every input, or an input that breaks it. If qed can't tell, it says so. This is called formal verification.

The name comes from _quod erat demonstrandum_ (Q.E.D.), Latin for "what was to be shown". Mathematicians write it at the end of a proof.

## Install

```sh
$ npm i -D @iamnapo/qed
$ brew install z3
```

You need Node 26 or newer. [Z3](https://github.com/Z3Prover/z3) is the solver that qed uses for the maths.

## Usage

Wrap the body of a test in `proof`, and get its inputs from `any`:

```js
import assert from "node:assert/strict";
import test from "node:test";

import { any, assume, int, proof } from "@iamnapo/qed";

const clampPage = (page, pages) => Math.max(1, Math.min(page, pages));

test(
	"always shows a page that exists",
	proof(() => {
		const page = any(int);
		const pages = any(int);
		assume(pages >= 1);
		const shown = clampPage(page, pages);
		assert.ok(shown >= 1);
		assert.ok(shown <= pages);
	}),
);
```

This test passes, so the rule holds for all whole numbers with at least one page. Remove the `assume` and it fails, since there's no page to show when `pages` is 0:

```
not true for page = 0, pages = 0

  assert.ok(shown <= pages);
  at tests/clamp-page.test.js:15:3

  shown = 1
```

## How it works

`any(int)` means "any whole number", and `assume` narrows it down. From the ranges that are left, qed counts the possible combinations. Two inputs from 1 to 300 make 90,000.

- Up to 100,000 combinations, qed runs your code with all of them.
- Above that, qed asks Z3 for an input that breaks an assertion, then runs your code with it to confirm. You never see a failure that didn't happen.

Running the code supports much more of the language than Z3 does. If qed gets stuck on a proof, try a smaller range:

```js
const label = (count) => (count > 99 ? "99+" : String(count));

test(
	"fits in the badge",
	proof(() => {
		const count = any(int);
		assume(count >= 0 && count <= 10_000);
		assert.ok(label(count).length <= 3);
	}),
);
```

## Writing a proof

First, list the inputs, one per line:

| Input          | Values                                                         |
| -------------- | -------------------------------------------------------------- |
| `any(int)`     | Whole numbers from `-(2 ** 53 - 1)` to `2 ** 53 - 1`, and `-0` |
| `any(number)`  | All numbers, including fractions, `NaN`, `Infinity` and `-0`   |
| `any(bigint)`  | All bigints                                                    |
| `any(boolean)` | `true` and `false`                                             |

For anything else, start from one of these: `String(n)`, `[a, b, c]` or `{ count: n }`.

Next, use `assume` to skip the inputs you don't care about. Put it before the code that uses them. A small range needs both ends, as in `assume(n >= 1 && n <= 300)`.

Finally, use `assert` to say what should be true.

If a rule looks right but fails, check for these:

- JavaScript rounds whole numbers past `2 ** 53`, so `(n * 3) / 3 === n` is false for some `n`. Set an upper limit.
- `-0 === 0` is true, but `assert.equal` from `node:assert/strict` treats them as different. If that doesn't matter to you, use `assert.ok(a === b)`.

## Examples

Check that a rewritten function still gives the same answers:

```js
const isLeapOld = (year) => {
	if (year % 400 === 0) return true;
	if (year % 100 === 0) return false;
	return year % 4 === 0;
};

const isLeap = (year) => year % (year % 100 === 0 ? 400 : 4) === 0;

test(
	"the new isLeap matches the old one",
	proof(() => {
		const year = any(int);
		assert.ok(isLeap(year) === isLeapOld(year));
	}),
);
```

Check that splitting a bill doesn't lose a cent:

```js
const split = (cents, people) =>
	Array.from({ length: people }, (_, index) => Math.floor(cents / people) + (index < cents % people ? 1 : 0));

test(
	"no cent gets lost",
	proof(() => {
		const cents = any(int);
		const people = any(int);
		assume(cents >= 0 && cents <= 5000 && people >= 1 && people <= 12);
		const total = split(cents, people).reduce((sum, share) => sum + share, 0);
		assert.ok(total === cents);
	}),
);
```

Check that an empty cart is always closed:

```js
const removeItem = (cart) => ({ ...cart, items: cart.items - 1 });

test(
	"closes when it's empty",
	proof(() => {
		const items = any(int);
		const isOpen = any(boolean);
		assume(items >= 1);
		const cart = removeItem({ items, isOpen });
		assert.ok(cart.items > 0 || !cart.isOpen);
	}),
);
```

This one finds a bug. Removing the last item doesn't close the cart:

```
not true for items = 1, isOpen = true

  assert.ok(cart.items > 0 || !cart.isOpen);
  at tests/cart.test.js:15:3
```

Check a loop against its formula:

```js
const sumTo = (n) => {
	let sum = 0;
	for (let i = 1; i <= n; i += 1) sum += i;
	return sum;
};

test(
	"adds up the numbers from 1 to n",
	proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 1_000_000);
		assert.ok(sumTo(n) === (n * (n + 1)) / 2);
	}),
);
```

Check that a retry stops as soon as it works:

```js
const retry = async (save, tries) => {
	try {
		return await save();
	} catch (error) {
		if (tries === 1) throw error;
		return retry(save, tries - 1);
	}
};

test(
	"stops when it works",
	proof(async () => {
		const tries = any(int);
		const failures = any(int);
		assume(tries >= 1 && tries <= 50 && failures >= 0 && failures < tries);
		let calls = 0;
		const save = async () => {
			calls += 1;
			if (calls <= failures) throw new Error("offline");
		};
		await retry(save, tries);
		assert.ok(calls === failures + 1);
	}),
);
```

## Reading the result

| Result                            | Meaning                                                                      |
| --------------------------------- | ---------------------------------------------------------------------------- |
| The test passes                   | For every input, the code finishes and all its assertions hold               |
| `not true for n = 4`              | An assertion fails for this input                                            |
| `throws … for n = 4`              | The code throws for this input                                               |
| `never ends for n = 4`            | The code doesn't finish for this input                                       |
| `checks nothing for n = 4`        | The code finishes without reaching an assertion for this input               |
| `no input reaches this assertion` | The assertion never runs                                                     |
| `I don't know: …`                 | qed can't tell. The message shows where it got stuck, and often what to try. |

When a test passes, it also prints what the proof relies on, after a `∎`:

| Note                          | Meaning                                                                          |
| ----------------------------- | -------------------------------------------------------------------------------- |
| `assumes n >= 1`              | Other inputs were skipped                                                        |
| `ran all 10,002 combinations` | The code ran with every input                                                    |
| `limit: …`                    | Something else has to be true too, such as the stack having room for 1,000 calls |

## Supported code

Up to 100,000 combinations, you can write ordinary code. Strings, arrays, objects, classes, `async` functions and everything in `node:assert` work.

Above that, stick to code that calculates and decides. You can use numbers, bigints, booleans, objects that don't change, conditions, loops, recursion, `try`, `assert.ok`, `assert.equal`, `assert.notEqual`, `assert.strictEqual` and `assert.notStrictEqual`.

The known limits:

- Above 100,000 combinations, a loop only works if qed can figure out why it ends and what stays true in every round. It can for sums, counters and Euclid's algorithm.
- In ranges that large, fractions are often too hard for Z3, so use whole numbers when you can, such as cents for a price.
- Recursion can go 1,000 calls deep. After that, the stack may run out.
- Your code can't read values that are different every time, such as `Date.now()`, `Math.random()`, a timer or a file. Pass the value in and use `any` for it, or mock the function that reads it.
- A proof can't use a `let` or an object from outside it if something changes them.

## Without a test runner

`proof` returns an `async` function. Call it yourself, and it throws if the rule isn't proved:

```js
await proof(() => {
	const n = any(int);
	assert.ok(n * 0 === 0);
})();
```
