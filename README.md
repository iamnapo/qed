# @iamnapo/qed

> Tests check the inputs you thought of. This checks all of them.

[![build](https://badges.iamnapo.me/ci/iamnapo/qed)](https://github.com/iamnapo/qed/actions) [![npm](https://badges.iamnapo.me/npm/@iamnapo/qed)](https://www.npmjs.com/package/@iamnapo/qed)

qed is formal verification for JavaScript and TypeScript. You write a rule about your code as a test, and qed either proves it for every input or shows you an input that breaks it. When it can do neither, it says so.

## Install

```sh
$ npm i -D @iamnapo/qed
$ brew install z3
```

It needs Node 26 or newer, and [Z3](https://github.com/Z3Prover/z3).

## Usage

Put a proof where the function of a test would be:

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

It passes, so it's true for every whole number. Without the `assume` it fails, because there is no page 1 of 0:

```
not true for page = 0, pages = 0

  assert.ok(shown <= pages);
  at tests/clamp-page.test.js:15:3

  shown = 1
```

## How it works

`any(int)` stands for every whole number, and `assume` leaves some of them out. How the rest is checked depends on how many combinations the ranges of your inputs give. Two inputs from 1 to 300 give 90,000:

- Up to 100,000, your code runs with every one of them.
- Above that, Z3 looks for an input that breaks an assertion. When it finds one, your code runs with it, so every failure you see is real.

The first way can read much more of the language. So when a proof doesn't work, try a small range:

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

Start with the inputs, one on each line:

| Input          | Values                                                         |
| -------------- | -------------------------------------------------------------- |
| `any(int)`     | Whole numbers from `-(2 ** 53 - 1)` to `2 ** 53 - 1`, and `-0` |
| `any(number)`  | Every number, with fractions, `NaN`, `Infinity` and `-0`       |
| `any(bigint)`  | Every bigint                                                   |
| `any(boolean)` | `true` and `false`                                             |

Build everything else from them, as in `String(n)`, `[a, b, c]` or `{ count: n }`.

Then leave out the inputs you don't care about, before the code that uses them. Give a small range both ends, as in `assume(n >= 1 && n <= 300)`.

Last, say what should be true with `assert`.

Two inputs often break a rule that looks right:

- Whole numbers past `2 ** 53` are rounded, so `(n * 3) / 3 === n` is false for some `n`. Add an upper limit.
- `-0` is equal to `0` for `===`, but not for `assert.equal` from `node:assert/strict`. Use `assert.ok(a === b)` when the difference doesn't matter.

## What the result means

| Result                            | Meaning                                                                              |
| --------------------------------- | ------------------------------------------------------------------------------------ |
| The test passes                   | For every input, the code finishes and no assertion fails                            |
| `not true for n = 4`              | An assertion fails                                                                   |
| `throws … for n = 4`              | The code throws                                                                      |
| `never ends for n = 4`            | The code never finishes                                                              |
| `checks nothing for n = 4`        | The code finishes without an assertion                                               |
| `no input reaches this assertion` | The assertion never runs                                                             |
| `I don't know: …`                 | It may be true or false. The message says which line is the problem and what to try. |

A test that passes also prints what the proof depends on:

| Note                          | Meaning                                                                    |
| ----------------------------- | -------------------------------------------------------------------------- |
| `assumes n >= 1`              | Other inputs weren't checked                                               |
| `ran all 10,002 combinations` | Every input was run                                                        |
| `limit: …`                    | Something else that has to hold, such as room on the stack for 1,000 calls |

## What works

With up to 100,000 combinations, ordinary code works: strings, arrays, objects, classes, `async` functions and every assertion of `node:assert`.

In a larger range, qed can follow code that calculates and decides. That's numbers, bigints, booleans, objects that don't change, conditions, loops, recursion, `try` and `assert.ok`.

The known limits:

- In a larger range, a loop only works when qed finds out by itself why it ends and what stays true in every round. It can do that for sums, counters and Euclid's algorithm.
- Fractions in a larger range are often too hard for Z3. Whole numbers work better, such as cents for a price.
- Recursion can be up to 1,000 calls deep, because the stack may run out.
- Code can't read anything that's different every time, such as `Date.now()`, `Math.random()`, a timer or a file. Pass the value in and use `any` for it, or mock the function that reads it.
- Everything else outside the proof has to stay the same, so it can't use a `let` or an object that something changes.

## Without a test runner

`proof` returns an `async` function that throws when the rule isn't proved:

```js
await proof(() => {
	const n = any(int);
	assert.ok(n * 0 === 0);
})();
```
