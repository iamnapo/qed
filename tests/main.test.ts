import loose from "node:assert";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import test from "node:test";
import { setTimeout } from "node:timers/promises";
import { pathToFileURL } from "node:url";
import { stripVTControlCharacters } from "node:util";

import { any, assume, bigint, boolean, int, number, proof } from "../source/index.ts";
import { findRule, Program } from "../source/reader.ts";
import { guess } from "../source/resolve.ts";
import { countdown, runnerFor } from "../source/runner.ts";

import clampPage from "./fixtures/clamp-page.ts";
import * as maths from "./fixtures/maths.ts";
import { gcd, LAST_PAGE, sumTo } from "./fixtures/maths.ts";
import { load } from "./fixtures/symbolic.ts";

type Proof = ReturnType<typeof proof>;

const MILLION = 1_000_000;
const ROOT = 2 ** 0.5;
const QED = new URL("../source/index.js", import.meta.url).href;

const notesOf = async (proved: Proof): Promise<string[]> => {
	const notes: string[] = [];
	await proved({
		diagnostic: (note: string) => {
			notes.push(stripVTControlCharacters(note).replace(/^∎ /, ""));
		},
	});
	return notes;
};

const messageOf = async (proved: Proof): Promise<string> => {
	try {
		await proved();
	} catch (error) {
		return (error as Error).message;
	}

	return "proved";
};

const folder = realpathSync(mkdtempSync(path.join(tmpdir(), "qed-")));
process.once("exit", () => {
	rmSync(folder, { recursive: true, force: true });
});

let files = 0;
const runFile = (
	text: string,
	{
		args = ["--test", "--test-reporter=tap"],
		extension = "mjs",
		bin = "",
		env = {},
	}: { args?: string[]; extension?: string; bin?: string; env?: NodeJS.ProcessEnv } = {},
): { status: number | null; output: string; file: string } => {
	files += 1;
	const file = path.join(folder, `file-${files}.${extension}`);
	writeFileSync(
		file,
		text.replaceAll("@iamnapo/qed", () => QED).replaceAll("@self", () => `./${path.basename(file)}`),
	);
	const { NODE_TEST_CONTEXT: _, ...rest } = process.env;
	const { status, stdout, stderr } = spawnSync(process.execPath, [...args, file], {
		cwd: folder,
		encoding: "utf8",
		env: { ...rest, PATH: bin ? `${bin}${path.delimiter}${rest["PATH"]}` : rest["PATH"], ...env },
	});
	return { status, output: stripVTControlCharacters(`${stdout}\n${stderr}`), file };
};

const binWith = (text: string): string => {
	const bin = mkdtempSync(path.join(folder, "bin-"));
	writeFileSync(path.join(bin, "z3"), text, { mode: 0o755 });
	return bin;
};

const HEAD = `
import assert from "node:assert/strict";
import test, { describe } from "node:test";
import { any, assume, bigint, int, proof } from "@iamnapo/qed";
const clampPage = (page, pages) => Math.max(1, Math.min(page, pages));
`;
const CLAMP = `proof(() => {
	const page = any(int);
	const pages = any(int);
	assume(pages >= 1);
	assert.ok(clampPage(page, pages) <= pages);
})`;

await test(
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

await test(
	"pythagoras",
	proof(() => {
		const a = any(bigint);
		const b = any(bigint);
		const c = any(bigint);
		assume((a + b) ** 2n === 2n * a * b + c ** 2n);
		assert.ok(a ** 2n + b ** 2n === c ** 2n);
	}),
);

await test(
	"the sum of 1 to n",
	proof(() => {
		const n = any(int);
		assume(n >= 1);
		assume(n <= MILLION);
		assert.ok(sumTo(n) === (n * (n + 1)) / 2);
	}),
);

await test(
	"Euclid's loop ends, and gives at least 1",
	proof(() => {
		const a = any(int);
		const b = any(int);
		assume(a >= 1 && a <= MILLION);
		assume(b >= 1 && b <= MILLION);
		assert.ok(gcd(a, b) >= 1);
	}),
);

await test(
	"the sum of squares",
	proof(() => {
		const n = any(int);
		assume(n >= 0);
		assume(n <= 165_139);
		assert.ok(maths.sumOfSquares(n) === (n * (n + 1) * (2 * n + 1)) / 6);
	}),
);

await test(
	"equal, when the sides are never 0",
	proof(() => {
		const n = any(int);
		assume(n >= 1);
		assume(n <= 165_139);
		assert.equal(maths.sumOfSquares(n), (n * (n + 1) * (2 * n + 1)) / 6, "the sum of squares");
		assert.notEqual(maths.sumOfSquares(n), 0);
	}),
);

await test(
	"equal tells 0 from -0, and NaN is equal to itself",
	proof(() => {
		const n = any(int);
		const x = any(number);
		const b = any(bigint);
		assert.equal(n, n);
		assert.strictEqual(x, x);
		assert.notStrictEqual(n === 0 ? 0 : 1, -0);
		assert.equal((b + 1n) ** 2n, b * b + 2n * b + 1n);
		assert.notEqual(n, b);
	}),
);

await test(
	"equal from node:assert treats 0 and -0 as the same",
	proof(() => {
		const n = any(int);
		const x = any(number);
		loose.equal(n % 1, 0);
		loose.equal(x, x);
	}),
);

await test(
	"the sum of squares of every bigint",
	proof(() => {
		const n = any(bigint);
		assume(n >= 0n);
		let sum = 0n;
		for (let i = 1n; i <= n; i += 1n) sum += i * i;
		assert.ok(6n * sum === n * (n + 1n) * (2n * n + 1n));
	}),
);

await test(
	"numbers with a fraction, NaN and Infinity",
	proof(() => {
		const x = any(number);
		const y = Math.max(0, Math.min(1, x));
		assert.ok((y >= 0 && y <= 1) || x !== x, "stays between 0 and 1");
	}),
);

await test(
	"constants, namespaces, closures and default parameters",
	proof(() => {
		const page = any(int);
		const isLast = any(boolean);
		const pick = (one: number, other = LAST_PAGE): number => (isLast ? other : one);
		let calls = 0;
		const count = (): void => {
			calls += 1;
		};

		count();
		count();
		assert.ok(maths.clamp(pick(page), 1, maths.LAST_PAGE) <= LAST_PAGE);
		assert.ok(calls === 2);
	}),
);

await test("recursion up to 1,000 deep", async () => {
	const notes = await notesOf(
		proof(() => {
			const n = any(int);
			const k = any(int);
			assume(n >= 0 && n <= 999);
			assume(k >= 0 && k <= 1000);
			assert.ok(maths.sumDown(n) + k === (n * (n + 1)) / 2 + k);
		}),
	);
	assert.ok(notes.some((note) => note.startsWith("limit: ") && note.includes("1,000 deep")));
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				const k = any(int);
				assume(n >= 0 && n <= 9000);
				assume(k >= 0 && k <= 1000);
				assert.ok(maths.sumDown(n) + k - k === (n * (n + 1)) / 2);
			}),
		),
		/^I don't know: .*1,000/,
	);
});

await test("prints what it assumes, and its limits", async () => {
	assert.deepEqual(
		await notesOf(
			proof(() => {
				const a = any(int);
				const b = any(int);
				assume(a >= 0 && a <= 1000);
				assume(b >= 0 && b <= 1000);
				assert.ok(a ** 2 + b ** 2 >= 2 * a * b);
			}),
		),
		[
			"assumes a >= 0 && a <= 1000",
			"assumes b >= 0 && b <= 1000",
			"limit: `**` gives the exact result when it's a whole number up to 2^53. JavaScript leaves its rounding to the engine, and V8 does this",
		],
	);
	assert.deepEqual(
		await notesOf(
			proof(() => {
				const a = any(int);
				assume(a >= 1);
				assume(a <= 5000);
				const root = Math.sqrt(a);
				assert.ok(root <= a);
			}),
		),
		[
			"assumes a >= 1",
			"assumes a <= 5000",
			"ran all 5,000 combinations",
			`limit: \`Math.sqrt\` rounds as it does in this version of V8, ${process.versions.v8}. JavaScript leaves that to the engine`,
		],
	);
	const [limit = ""] = await notesOf(
		proof(() => {
			const a = any(bigint);
			assert.ok(a * a >= 0n);
		}),
	);
	assert.match(limit, /^limit: no bigint grows past the largest/);
	const [, root = ""] = await notesOf(
		proof(() => {
			const a = any(int);
			assume(a >= 2);
			assert.ok(a > ROOT);
		}),
	);
	assert.match(root, /^limit: `\*\*` rounds/);
});

await test("ranges can come from other inputs, in any order", async () => {
	const last = proof(() => {
		const n = any(int);
		const k = any(int);
		assume(k >= 1);
		assume(n % 2 === 0);
		assume(n > k);
		assume(n <= 50);
		assert.ok(k !== 49);
	});
	assert.match(await messageOf(last), /^not true for n = 50, k = 49\n/);
	const notes = await notesOf(
		proof(() => {
			const a = any(bigint);
			const b = any(int);
			const c = any(int);
			assume(a >= -3n);
			assume(a <= b && b < c && c === 4);
			assert.ok(a + 1n <= 4n && b <= 3);
		}),
	);
	assert.ok(notes.includes("ran all 56 combinations"), notes.join("\n"));
});

await test("a cheater is shown with its inputs, the assertion and the values", async () => {
	const message = await messageOf(
		proof(() => {
			const page = any(int);
			const pages = any(int);
			const shown = clampPage(page, pages);
			assert.ok(shown >= 1);
			assert.ok(shown <= pages, "there is no such page");
		}),
	);
	assert.match(message, /^not true for page = (-?\d+), pages = (-?\d+): there is no such page\n/);
	const [, page, pages] = /page = (-?\d+), pages = (-?\d+)/.exec(message) ?? [];
	assert.ok(clampPage(Number(page), Number(pages)) > Number(pages));
	assert.match(
		message,
		/\n {2}assert\.ok\(shown <= pages, "there is no such page"\);\n {2}at .*main\.test\.js:\d+:\d+\n\n {2}shown = 1$/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 1 && n <= 9);
				assert.equal(Math.min(n, 5), n, new RangeError("too large"));
			}),
		),
		/^not true for n = 6: too large\n/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 1 && n <= 9);
				assert.equal(Math.min(n, 5), n, "too large");
			}),
		),
		/^not true for n = 6: too large \(it's 5, not 6\)\n/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 1 && n <= 9);
				assert.deepEqual([Math.min(n, 5)], [n], "too large");
			}),
		),
		/^not true for n = 6: too large \(it's \[ 5 \], not \[ 6 \]\)\n/,
	);
});

await test("a cheater that only Z3 finds", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assert.ok(n * 2 !== 246_913_578);
			}),
		),
		/^not true for n = 123456789\n/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(bigint);
				if (n ** 3n === 1_881_365_963_625n) throw new RangeError("found it");
				assert.ok(n === n);
			}),
		),
		/^throws RangeError: found it for n = 12345n\n/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const x = any(number);
				assert.ok(x / 3 !== 41.15226300411523);
			}),
		),
		/^not true for x = 123\.456/,
	);
});

await test("prints values as JavaScript writes them", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const x = any(number);
				assume(x === 0 && 1 / x < 0);
				assert.ok(1 / x > 0);
			}),
		),
		/^not true for x = -0\n/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const x = any(number);
				assert.ok(x === x);
			}),
		),
		/^not true for x = NaN\n/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const a = any(bigint);
				const isOn = any(boolean);
				assume(a > 4n && a < 6n && isOn);
				assert.ok(a === 6n);
			}),
		),
		/^not true for a = 5n, isOn = true\n/,
	);
});

await test("a loop that never ends is a cheater", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const a = any(int);
				const b = any(int);
				assume(a >= 0 && b >= 0);
				assert.ok(maths.gcdOfLargest(a, b) >= 0);
			}),
		),
		/^never ends for a = 0, b = 0\n\n {2}while \(x % y !== 0\)/,
	);
	assert.match(await messageOf(proof(() => assert.ok(maths.gcdOfLargest(5, 0) >= 0))), /^never ends for any input\n/);
});

await test("a loop that only takes long isn't a cheater", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 1);
				let x = n;
				while (x !== 1) x = x % 2 === 0 ? x / 2 : 3 * x + 1;
				assert.ok(x === 1);
			}),
		),
		/^I don't know: /,
	);
});

await test("a proof that checks nothing fails", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n > 1);
			}),
		),
		/^checks nothing: it has no assertion/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				if (n > 1) return;
				assert.ok(n <= 1);
			}),
		),
		/^checks nothing for n = \d+: /,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assert.ok(n === n);
				if (n > 1 && n < 1) assert.ok(n === 5);
			}),
		),
		/^no input reaches this assertion, so it checks nothing\n\n {2}.*assert\.ok\(n === 5\)/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n > 1);
				assume(n < 1);
				assert.ok(n === 5);
			}),
		),
		/^no input reaches this assertion/,
	);
});

await test("an assume works from its own line on", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assert.ok(n !== 3);
				assume(n > 3);
			}),
		),
		/^not true for n = 3\n/,
	);
});

await test("any and assume only work inside a proof", () => {
	assert.throws(() => any(int), /^Error: `any` only works inside a proof\.$/);
	assert.throws(() => {
		assume(true);
	}, /^Error: `assume` only works inside a proof\.$/);
});

let outer = 1;
const list = [1, 2, 3];
const unknown: [name: string, proved: Proof, message: RegExp][] = [
	[
		"a function for an array that comes from `...`",
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= 1500);
			const deep = (left: number): number =>
				left === 0 ? 0 : 1 + Array.from(...([[left - 1], deep] as [number[], (one: number) => number]))[0]!;
			assert.ok(deep(n) === n);
		}),
		/calls itself more than 1,000 deep/,
	],
	[
		"a value of many types, asked for again and again",
		proof(() => {
			const n = any(int);
			const p = any(boolean);
			const q = any(boolean);
			const r = any(boolean);
			const some = r ? false : n;
			const a
				= p
					? null
					: q
						? undefined
						: some;
			const b
				= r
					? 1n
					: p
						? n + 1
						: q;
			const c = a || (b && (a || (b && (a || (b && (a || (b && (a || (b && 1)))))))));
			assert.ok(c !== 1.5);
		}),
		/this takes too many steps to follow/,
	],
	[
		"another assertion",
		proof(() => {
			const n = any(int);
			assert.deepEqual(n, n);
		}),
		/can't read `assert\.deepEqual`[^]*Try this: write `assert\.equal\(n, n\)`, or compare field by field/,
	],
	[
		"a sum that may be -0",
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= MILLION);
			assert.equal(sumTo(n), sumTo(n));
		}),
		/so `assert\.equal` may compare `0` with `-0`[^]*Try this: if that doesn't matter to you, use `assert\.ok\(a === b\)`/,
	],
	[
		"a remainder that may be -0",
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n <= MILLION);
			assert.notEqual(sumTo(n) % 1, -0);
		}),
		/may compare `0` with `-0`[^]*Try this: if that doesn't matter to you, use `assert\.ok\(a !== b\)`/,
	],
	[
		"a variable from outside",
		proof(() => {
			const n = any(int);
			assert.ok(n * outer === n);
		}),
		/`outer`[^]*n \* outer/,
	],
	[
		"an array from outside that changes",
		proof(() => {
			const n = any(int);
			assume(n >= 0 && n < 3);
			assert.ok(list[n] === n + 1);
		}),
		/something changes `list`[^]*list\.push\(4\)/,
	],
	[
		"the time",
		proof(() => {
			const n = any(int);
			assert.ok(Date.now() > n || n > 0);
		}),
		/Date/,
	],
	[
		"something random",
		proof(() => {
			const n = any(int);
			assert.ok(Math.random() < 1 || n > 0);
		}),
		/Math\.random[^]*make it an input with `any`/,
	],
	[
		"text",
		proof(() => {
			const n = any(int);
			assert.ok(String(n) !== "a");
		}),
		/can't read `String` with so many inputs[^]*at most 100,000/,
	],
	[
		"bitwise operators",
		proof(() => {
			const n = any(int);
			assert.ok((n & 7) <= 7);
		}),
		/can't work out `&`/,
	],
	[
		"loops that go around too often, whatever the inputs are",
		proof(() => {
			const n = any(int);
			let sum = 0;
			for (let i = 0; i < 40; i += 1)
				for (let j = 0; j < 40; j += 1) for (let k = 0; k < 40; k += 1) for (let m = 0; m < 40; m += 1) sum += 1;
			assert.ok(sum === 2_560_000 || n === 5);
		}),
		/too many steps/,
	],
	[
		"an index that is the name of a hidden property",
		proof(() => {
			const isOn = any(boolean);
			const key = (isOn ? "length" : "constructor") as unknown as number;
			assert.ok([1, 2][key] !== 5);
		}),
		/can't read this: the `\[…\]` takes/,
	],
	[
		"any in a loop",
		proof(() => {
			for (let i = 0; i < 2; i += 1) assert.ok(any(int) !== 5);
		}),
		/can't read `any` here[^]*const n = any\(int\)/,
	],
];
for (const index of [1, 2]) {
	unknown.push([
		`the variable of a loop around it, ${index}`,
		proof(() => {
			const n = any(int);
			assert.ok(n * index === index * n);
		}),
		/`index`/,
	]);
}

outer = 2;
list.push(4);

for (const [name, proved, message] of unknown) {
	await test(`doesn't know: ${name}`, async () => {
		const text = await messageOf(proved);
		assert.match(text, /^I don't know: /);
		assert.match(text, message);
		assert.match(text, /\n {2}at .*main\.test\.js:\d+:\d+/);
	});
}

const reverse = (text: string): string => [...text].toReversed().join("");
const isPalindrome = (n: number): boolean => {
	const digits = String(n);
	for (let i = 0; i < digits.length / 2; i += 1) if (digits[i] !== digits.at(-1 - i)) return false;
	return true;
};

const primesTo = (n: number): number[] => {
	const isPrime = Array.from({ length: n + 1 }, (_, i) => i > 1);
	for (let i = 2; i * i <= n; i += 1) for (let j = i * i; isPrime[i] && j <= n; j += i) isPrime[j] = false;
	return isPrime
		.keys()
		.filter((i) => isPrime[i])
		.toArray();
};

const orders = (items: number[]): number[][] =>
	items.length < 2
		? [items]
		:	items.flatMap((item, i) => orders(items.filter((_, j) => j !== i)).map((rest) => [item, ...rest]));
const DIGITS = "0123456789";

await test(
	"strings, when every input runs",
	proof(() => {
		const n = any(int);
		assume(n >= 0 && n < 2000);
		const digits = `${n}${n % 10}`;
		assert.ok(isPalindrome(n) === (reverse(String(n)) === String(n)));
		assert.ok(Number(reverse(digits).padStart(6, "0")) >= 0 && typeof digits === "string");
		assert.ok([...digits].map(Number).every((digit) => DIGITS[digit] === String(digit)));
	}),
);

await test(
	"arrays, when every input runs",
	proof(() => {
		const n = any(int);
		const k = any(int);
		assume(n >= 2 && n <= 60 && k >= 0 && k <= 2);
		const primes = primesTo(n);
		for (const prime of primes) assert.ok(primes.every((other) => other === prime || prime % other !== 0));
		const items = [5, 6, 7];
		[items[0], items[k]] = [items[k]!, items[0]!];
		const [first, ...rest] = items;
		assert.ok(first === k + 5 && Math.max(...items) === 7 && rest.length === 2);
		assert.ok(orders(items.slice(k)).length === [6, 2, 1][k]);
	}),
);

await test("a cheater with strings and arrays, also when there are too many inputs", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 0);
				const digits = [...String(n)];
				assert.ok(digits.toSorted((a, b) => Number(a) - Number(b)).join("") === String(n));
			}),
		),
		/^not true for n = 10\n[^]*digits = \["1", "0"\]/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 0 && n <= 50_000);
				const items = [n];
				items.push(items[0]! + 1);
				assert.ok(items.reduce((sum, item) => sum + item, 0) !== 86_419);
			}),
		),
		/^not true for n = 43209\n/,
	);
});

await test("a failure shows the message of an error, empty values and the line that throws", () => {
	const { output } = runFile(`${HEAD}
		const first = (n) => { if (n > 3) throw "bad"; return n; };
		const second = (n) => { if ([n][0] > 3) throw "bad"; return n; };
		test("message", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 10);
			const nothing = null;
			const pair = [NaN, n];
			assert.ok(nothing !== null || pair[1] < 5, new RangeError("too large"));
		}));
		test("line", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 10);
			try { first(n); } catch {}
			assert.ok(second(n) > 0);
		}));
		test("again", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 10);
			try { second(n); } catch {}
			if ([n][0] > 3) throw "bad";
			assert.ok(n > 0);
		}));
		test("rethrown", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 10);
			try { second(n); } catch (error) { throw error; }
			assert.ok(n > 0);
		}));
		test("finally", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 10);
			let open = 1;
			try {
				if (n > 3) throw new RangeError("late");
			} finally {
				open -= 1;
			}
			assert.ok(open === 0);
		}));
		const find = (list) => {
			let i = 0;
			while (list[i].x !== 5) {
				i += 1;
			}
			return i;
		};
		const steps = (list) => {
			let count = 0;
			for (let i = 0; i < 5; i += list[i].y.z) {
				count += 1;
			}
			return count;
		};
		const read = (list) =>
			list[1].w;
		test("while", proof(() => { const n = any(int); assume(n >= 1 && n <= 4); assert.ok(find([{ x: n }]) >= 0); }));
		test("update", proof(() => { const n = any(int); assume(n >= 1 && n <= 4); assert.ok(steps([{ x: n }]) >= 0); }));
		test("arrow", proof(() => { const n = any(int); assume(n >= 1 && n <= 4); assert.ok(read([{ x: n }]) >= 0); }));
		test("update with many inputs", proof(() => {
			const n = any(bigint);
			assume(n >= 0n);
			let sum = 0n;
			for (let i = 10n; i > 0n; i -= 12n / (n - 7n)) {
				sum += 1n;
				if (sum > 3n) break;
			}
			assert.ok(sum >= 0n);
		}));
		test("changed and long lists", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 9);
			const items = [n];
			items.push(n + 1);
			const long = Array.from({ length: 50_000 }, () => n);
			assert.ok(items.length === 1);
		}));
	`);
	assert.match(output, /not true for n = 5: too large\n[^]*nothing = null\n\s+pair = \[NaN, 5\]/);
	assert.equal(output.match(/throws bad for n = 4\n\s+const second = /g)?.length, 2, output);
	assert.match(output, /throws bad for n = 4\n\s+if \(\[n\]\[0\] > 3\) throw/);
	assert.match(output, /throws RangeError: late for n = 4\n\s+if \(n > 3\) throw/);
	assert.match(output, /reading 'x'\) for n = 1\n\s+while \(/);
	assert.match(output, /reading 'z'\) for n = 1\n\s+for \(/);
	assert.match(output, /reading 'w'\) for n = 1\n\s+list\[1\]\.w;/);
	assert.match(output, /Division by zero for n = 7n\n\s+for \(/);
	assert.match(output, /items = \[1, 2\]\n\s+long = \[1, [1, ]{980,}…\n/);
});

await test("counts the calls that go through a method of an array", async () => {
	const nested = (n: number): number => (n === 0 ? 0 : [n].map((one) => nested(one - 1))[0]!);
	assert.equal(nested(5), 0);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				const isOn = any(boolean);
				assume(n >= 0 && n <= 600);
				const deep = (left: number): number => (left === 0 ? 0 : [left].map((one) => deep(one - 1))[0]!);
				assert.ok(deep(n) === 0 || isOn);
			}),
		),
		/^I don't know: calls itself more than 1,000 deep for n = 500/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 0 && n <= 1500);
				let all = [0].values();
				for (let i = 0; i < n; i += 1) all = [all].values().map((inner) => inner.toArray().length);
				assert.ok(all.toArray().length === 1);
			}),
		),
		/^I don't know: calls itself more than 1,000 deep for n = 1001/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const n = any(int);
				assume(n >= 0 && n <= 1500);
				const deep = (left: number): unknown => ({
					valueOf: () => (left === 0 ? 0 : 1 + (deep(left - 1) as number)),
				});
				assert.equal(1 + (deep(n) as number), n + 1);
			}),
		),
		/^I don't know: calls itself more than 1,000 deep for n = \d+/,
	);
});

await test("values that swap their types", async () => {
	assert.equal(
		await messageOf(
			proof(() => {
				const n = any(bigint);
				let [on, off]: (bigint | null)[] = [n, null];
				for (let i = 0n; i < 16n; i += 1n) if (n % 32n > i) [on, off] = [off!, on!];
				assert.ok((on ?? off) === n);
			}),
		),
		"proved",
	);
});

await test("a value that is a number or a bigint doesn't grow in a loop", async () => {
	assert.equal(
		await messageOf(
			proof(() => {
				const n = any(int);
				const isOn = any(boolean);
				let x: bigint | number = isOn ? 1 : 1n;
				for (let i = 0; i < 40; i += 1) x = n > i ? -x : x;
				assert.ok(x === 1 || x === -1 || x === 1n || x === -1n);
			}),
		),
		"proved",
	);
});

await test("an assertion that only a few inputs reach", async () => {
	assert.deepEqual(
		await notesOf(
			proof(() => {
				const n = any(int);
				assume(n >= 0 && n <= 1e9);
				assert.ok(n >= 0);
				if (n * 3 === 370_370_367) assert.ok(n >= 0);
				if (n * 7 === 864_197_523) assert.ok(true);
			}),
		),
		["assumes n >= 0 && n <= 1e9"],
	);
});

const HUGE = 10n ** 400n;

await test("limits that are larger than any number", async () => {
	for (const proved of [
		proof(() => {
			const n = any(int);
			assert.ok(n < HUGE);
		}),
		proof(() => {
			const b = any(bigint);
			assume(b >= 0n && b <= HUGE);
			assert.ok(b + 1n > b);
		}),
		proof(() => {
			const b = any(bigint);
			assume(b > 1_000_000_000_000_000_000_000_000_000_000n);
			assert.ok(b > 5n);
		}),
	])
		assert.equal(await messageOf(proved), "proved");
});

await test("an assume that leaves nothing, next to an input without a range", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const a = any(int);
				const b = any(int);
				assume(a > 5 && a < 3);
				assert.ok(a < b);
			}),
		),
		/^no input reaches this assertion/,
	);
	assert.match(
		await messageOf(
			proof(() => {
				const a = any(int);
				const b = any(number);
				assume(a > 50 && a < 30);
				assert.ok(a < b);
			}),
		),
		/^no input reaches this assertion/,
	);
});

await test("an assertion in another file that no input reaches", () => {
	writeFileSync(
		path.join(folder, "check.mjs"),
		"import assert from \"node:assert/strict\"; export const check = (n) => { if (n > 5 && n < 5) assert.ok(n); assert.ok(n); };",
	);
	const { output } = runFile(`${HEAD}
		import { check } from "./check.mjs";
		test("an assertion", proof(() => { const n = any(int); assume(n > 0); check(n); }));
		test("no inputs", proof(() => { const n = any(int); assume(n > 5 && n < 3); check(n); }));
	`);
	assert.equal(output.match(/no input reaches this assertion/g)?.length, 2);
	writeFileSync(
		path.join(folder, "twin.mjs"),
		"import assert from \"node:assert/strict\";\nexport const check = (n) => {\nif (n < 0)\nassert.ok(n);\n};",
	);
	const twin = runFile(
		`import { any, assume, int, proof } from "@iamnapo/qed"; import { check } from "./twin.mjs"; import assert from "node:assert/strict";
await proof(() => { const n = any(int); assume(n >= 0 && n <= 9); check(n);

assert.ok(n >= 0); })();`,
		{ args: [] },
	);
	assert.match(twin.output, /no input reaches this assertion[\s\S]*twin\.mjs:4:/);
});

await test("an outer variable is refused also when every input runs", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const isOn = any(boolean);
				assert.ok(isOn || outer === 2);
			}),
		),
		/^I don't know: .*`outer`/,
	);
});

await test("works in every place where a test can be", () => {
	const { status, output } = runFile(`${HEAD}
		const named = () => {
			const n = any(int);
			assert.ok(n <= Number.MAX_SAFE_INTEGER);
		};
		test("named", proof(named));
		describe("a group", () => { test("grouped", ${CLAMP}); });
		test("inside", async (t) => { await ${CLAMP}(t); });
		test("with a context", async (t) => { await t.test("nested", ${CLAMP}); });
		test.skip("skipped", ${CLAMP});
	`);
	assert.equal(status, 0, output);
	for (const name of ["named", "grouped", "inside", "nested", "skipped"])
		assert.match(output, new RegExp(String.raw`^ *ok \d+ - ${name}`, "m"));
	assert.match(output, /^ *# ∎ assumes pages >= 1$/m);
});

await test("a proof that's made in a test and never runs fails it", () => {
	const { status, output } = runFile(`${HEAD}
		test("forgotten", () => ${CLAMP});
		test("not awaited", () => { proof(() => { assert.ok(any(int) < 5); })(); });
		test("good", ${CLAMP});
	`);
	assert.equal(status, 1);
	assert.match(output, /^not ok \d+ - forgotten$/m);
	assert.match(output, /This proof never ran/);
	assert.match(output, /^not ok \d+ - not awaited$/m);
	assert.match(output, /^ok \d+ - good$/m);
});

for (const [name, options] of Object.entries({
	"with Node directly": { args: [] },
	"with source maps": { args: ["--enable-source-maps", "--test"] },
	"in one process": { args: ["--test", "--test-isolation=none"] },
	"with coverage": { args: ["--test", "--experimental-test-coverage"] },
	"as TypeScript": { extension: "mts" },
})) {
	await test(`runs ${name}`, () => {
		const text
			= options && "extension" in options ? HEAD.replace("(page, pages)", "(page: number, pages: number): number") : HEAD;
		const { status, output, file } = runFile(
			`${text}
			test("right", ${CLAMP});
			test("wrong", proof(() => {
				const n = any(int);
				assert.ok(clampPage(n, 5) === n);
			}));
		`,
			options,
		);
		assert.equal(status, 1);
		assert.match(output, /pass 1/);
		assert.match(output, /fail 1/);
		assert.match(output, /not true for n = (?:0|-?\d+)/);
		const line
			= readFileSync(file, "utf8")
				.split("\n")
				.findIndex((one) => one.includes("clampPage(n, 5)")) + 1;
		assert.match(output, new RegExp(String.raw`${path.basename(file)}:${line}:\d+`));
	});
}

await test("a name used too early throws", () => {
	const { output } = runFile(`${HEAD}
		test("early", proof(() => {
			const n = any(int);
			const read = () => later;
			const first = n > 55_555_555 ? read() : 0;
			const later = 1;
			assert.ok(first <= later);
		}));
	`);
	assert.match(output, /throws ReferenceError: .* for n = \d+/);
});

await test("values from outside that are worked out, or come later", () => {
	const helper = path.join(folder, "helper.mjs");
	writeFileSync(
		helper,
		"import assert from \"node:assert/strict\"; export const half = (n) => { assert.ok(n >= 0); return n / 2; };",
	);
	const { status, output } = runFile(`${HEAD.replace("bigint,", "bigint, boolean,")}
		import { half } from "./helper.mjs";
		import { check } from "data:text/javascript,import assert from 'node:assert/strict'; export const check = (n) => { assert.ok(n === n); };";
		const twice = (n) => { let sum = 0; for (let i = 0; i < 2; i += 1) sum += n; return sum; };
		const TEN = twice(5);
		test("early", proof(() => { const n = any(int); assume(n >= 1); assert.ok(n * TEN > n && half(n) < n + LATER); }));
		const LATER = 1;
test("at the start of a line", proof(
() => { const n = any(int); assert.ok(n === n); }));
		test("in a data module", proof(() => { const isOn = any(boolean); if (isOn) assert.ok(isOn); else check(1); }));
		const below = (n) => {
			const sum = add();
			const one = 1;
			function add() { let i = 0; while (i < n) i += 1; return i; }
			return sum + one;
		};
		const SIX = below(5);
		test("a loop in a function below its first use", proof(() => { const n = any(int); assert.ok(SIX === 6 || n > 0); }));
	`);
	assert.equal(status, 0, output);
});

await test("a const that comes from the text of functions", () => {
	const { output } = runFile(`${HEAD}
		const same = (n) => n;
		const short = n => n;
		const ORDER = short < same;
		test("order", proof(() => { const n = any(int); assume(n >= 0 && n <= 1e12); assert.ok(n !== 7 || ORDER); }));`);
	assert.match(output, /not true for n = 7/);
});

await test("files with a default export that has no name", () => {
	writeFileSync(path.join(folder, "class.mjs"), "export default class {} export const same = (n) => n;");
	const { status, output } = runFile(`${HEAD}
		import { same } from "./class.mjs";
		export default function () { test("inside", proof(() => { const n = any(int); assert.ok(n === n); })); }
		test("right", proof(() => { const n = any(int); assert.ok(same(n) === n); }));
	`);
	assert.equal(status, 0, output);
});

const late = (name: string, { close = "x; return 7;", before = "", after = "assert.ok(h() === 7);" }): string => `
	test("${name}", proof(() => {
		const n = any(int);
		assume(n > 0 && n < 2 ** 50);
		let h = () => 0;
		const f = (isOut) => {
			${before}
			h = () => { ${close} };
			if (isOut) return 0;
			let x = 1;
			return x;
		};
		f(n * 3 === 3_703_703_670_369);
		${after}
	}));`;

await test("variables that may have no value yet", () => {
	const { output } = runFile(`${HEAD}
	${late("read", {})}
	${late("written", { close: "x = 5; return 7;" })}
	${late("written in a loop", { close: "x = 7; return x;", after: "let s = 7; for (let i = 0; i < n; i += 1) s = h(); assert.ok(s === 7);" })}
	${late("left out of one branch", { before: "if (!isOut) return 1;", after: "h(); assert.ok(n > 0);" })}
	test("changed by calls", proof(() => {
		const n = any(int);
		const b = any(int);
		assume(n >= 1 && n <= 900 && b < 2 ** 50);
		let g = (k) => k;
		if (b > 0) {
			let x = 0;
			g = function self(k) {
				x = k;
				if (k > 0) self(k - 1);
				assert.ok(x === k || b * 3 !== 3_703_703_670_369);
				return x;
			};
		}
		g(n);
		assert.ok(n > 0);
	}));
`);
	assert.equal(output.match(/^not ok /gm)?.length, 5, output);
	assert.equal(output.match(/throws ReferenceError: .* for n = 1234567890123$/gm)?.length, 3, output);
	assert.equal(output.match(/I don't know: /g)?.length, 2, output);
});

await test("doesn't know: a file that changed after the tests started", () => {
	const helper = path.join(folder, "next.mjs");
	writeFileSync(helper, "export const next = (n) => n - 1;");
	const { status, output } = runFile(`${HEAD}
	import { writeFileSync } from "node:fs";
	import { next } from "./next.mjs";
	test("writes", () => { writeFileSync(${JSON.stringify(helper)}, "export const next = (n) => n + 1;"); });
	test("next", async (t) => {
		await proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(next(n) > n); })(t);
	});
`);
	assert.equal(status, 1);
	assert.match(output, /I don't know: `next\.mjs` changed after the tests started/);
});

await test("doesn't know: a name that two files export", () => {
	writeFileSync(path.join(folder, "one.mjs"), "export let x = 1;");
	writeFileSync(path.join(folder, "two.mjs"), "export const x = 5;");
	writeFileSync(path.join(folder, "both.mjs"), "export * from \"./one.mjs\"; export * from \"./two.mjs\";");
	const { status, output } = runFile(`${HEAD}
	import * as both from "./both.mjs";
	test("x", proof(() => { const n = any(int); assert.ok(n * 7 !== 86_419_752_307 || both.x === 5); }));
`);
	assert.equal(status, 1);
	assert.match(output, /I don't know: `x` is a `let`/);
});

await test("doesn't know: a value that another file reads too early", () => {
	const first = path.join(folder, "first.mjs");
	writeFileSync(
		first,
		`${HEAD.replaceAll("@iamnapo/qed", () => QED)}
	import "./other.mjs";
	export function make() { return proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(n < LIMIT); }); }
	const LIMIT = 10;`,
	);
	writeFileSync(
		path.join(folder, "other.mjs"),
		"import test from \"node:test\"; import { make } from \"./first.mjs\"; await test(\"made\", make());",
	);
	const { status, output } = runFile("import \"./first.mjs\";");
	assert.equal(status, 1);
	assert.match(output, /I don't know: `LIMIT` may have no value yet when this proof runs/);
});

await test("a cheater that throws something without a text", async () => {
	assert.match(
		await messageOf(
			proof(() => {
				const isOn = any(boolean);
				let deep: unknown[] = [];
				for (let i = 0; i < 50_000; i += 1) deep = [deep];
				if (isOn) throw deep as unknown as Error;
				assert.ok(!isOn);
			}),
		),
		/^throws something that can't be shown for isOn = true/,
	);
});

const untrusted = {
	"a const that comes after an awaited test": `
	await test("late", proof(() => { const n = any(int); assert.ok(n < n + LATER || n > 5); }));
	const LATER = 1;`,
	"a const that comes later, by another name": `
	const LATER = 1;
	function early() { return test("late", proof(() => { const n = any(int); assert.ok(n < n + SAME || n > 5); })); }
	await early();
	const SAME = LATER;`,
	"a number that someone added to Number": `
	Number.LIMIT = 10;
	before(() => { Number.LIMIT = 11; });
	test("added", proof(() => { const isOn = any(boolean); assert.ok(Number.LIMIT === 10 || isOn); }));`,
	"a method that someone added to functions": `
	Function.prototype.at = () => 5;
	const same = (n) => n;
	test("added", proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(same.at(n) === 5); }));`,
	"code that's nested too deep to read": `
	export const nested = ${"(".repeat(1500)}1${")".repeat(1500)};
	test("nested", ${CLAMP});`,
	"a mock of Math": `
	before(() => { mock.method(Math, "floor", (x) => x); });
	test("mocked", proof(() => { const isOn = any(boolean); assert.ok(Math.floor(1.5) === 1 || isOn); }));`,
	"a const that takes too long": `
	const spin = (n) => { let i = 0; while (i < n) i += 1; return i; };
	const count = (n) => (n < 2 ? n : count(n - 1) + count(n - 2));
	const LAST = spin(5) + count(39);
	test("slow", proof(() => { const n = any(bigint); assert.ok(n < 10n ** 40n || LAST === undefined); }));`,
	"a const next to one that waits": `
	await test("late", proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(n < LIMIT); }));
	const data = await 1, LIMIT = 10;`,
	"a default export that comes later": `
	import next from "@self";
	await test("late", proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(next(n) > n); }));
	export default (n) => n + 1;`,
	"a const that comes from a property of a function": `
	const settings = (n) => n;
	settings.size = process.argv.length;
	const SIZE = settings["size"];
	test("size", proof(() => { const n = any(int); assert.ok(SIZE === undefined || n === n); }));`,
	"the text of a function, in a const": `
	const same = (n) => n;
	const SIZE = 1000 - String(same).length;
	test("text", proof(() => { const n = any(int); assume(n >= 0 && n <= SIZE); assert.ok(n < 993); }));`,
	"the text of a function": `
	const same = (n) => n;
	let calls = 0;
	same.toString = () => { calls += 1; return "a".repeat(calls > 20 ? 2 : 1); };
	test("text", proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(String(same) === "a"); }));`,
	"a method of a function": `
	const same = (n) => n;
	same.at = () => 5;
	test("method", proof(() => { const n = any(int); assume(n >= 0 && n <= 5); assert.ok(same.at(n) === 5); }));`,
	"a promise": `
	const LATER = Promise.resolve(5);
	test("promise", proof(() => { const n = any(int); assert.ok(LATER === 5 || n < 1e12); }));`,
	"a rule from another scope, next to one with the same text": `
	const double = (n) => n * 2;
	const claim = (rule) => { test("claim", proof(rule)); };
	test("right", proof(() => { const n = any(int); assume(n >= 0 && n <= 9); assert.ok(double(n) >= n); }));
	describe("a group", () => {
		const double = (n) => -n;
		claim(() => { const n = any(int); assume(n >= 0 && n <= 9); assert.ok(double(n) >= n); });
	});`,
	"deep calls, with a helper below its first use": `
	const count = (n) => (n === 0 ? 0 : 1 + count(n - 1));
	test("deep", proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 5000);
		const sum = sumTo(3);
		assert.ok(count(n) + sum === n + 6);
		function sumTo(k) { let s = 0; for (let i = 1; i <= k; i += 1) s += i; return s; }
	}));`,
	"more arguments than qed's own copy can take": `
	const first = (...list) => list[0];
	test("many", proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 9);
		const list = Array.from({ length: 70_000 }, () => 0);
		assert.ok(first(...list) === 0);
		if (n === 0) first[1] = 1;
		assert.ok(first[1] === 1);
	}));`,
	"calls that go around through many functions": `
	${Array.from({ length: 40 }, (_, i) => `const g${i} = (n) => ${i === 39 ? "count" : `g${i + 1}`}(n);`).join("\n")}
	const count = (n) => (n <= 0 ? 0 : 1 + (n % 2 === 0 ? g0(n - 1) : count(n - 1)));
	test("deep", proof(() => {
		const n = any(int);
		const m = any(int);
		assume(n >= 0 && n <= 999);
		assert.ok(count(n) === n || m !== 123_456_789);
	}));`,
	"parentheses around an assertion": `
	test("parentheses", proof(() => { const isOn = any(boolean); (assert.ok)(isOn || !isOn); }));`,
};
for (const [name, text] of Object.entries(untrusted)) {
	await test(`doesn't know: ${name}`, () => {
		const { status, output } = runFile(
			`${HEAD.replace("{ describe }", "{ before, describe, mock }").replace("bigint,", "bigint, boolean,")}${text}`,
		);
		assert.equal(status, 1, output);
		assert.match(output, /I don't know: /);
	});
}

await test("reads hexadecimal numbers as V8 does", () => {
	const { output } = runFile(`${HEAD}
	test("hex", proof(() => {
		const n = any(bigint);
		assume(n >= 144115188075855800n && n <= 0x20000000000001f);
		assert.ok(n <= 144115188075855880n);
	}));
`);
	assert.match(output, /not true for n = 1441151880758558[89]\dn/);
});

await test("reads the files that the test reads", () => {
	const dual = path.join(folder, "node_modules", "dual");
	mkdirSync(dual, { recursive: true });
	writeFileSync(
		path.join(dual, "package.json"),
		JSON.stringify({ type: "module", exports: { dev: "./dev.js", import: "./import.js", require: "./require.js" } }),
	);
	writeFileSync(path.join(dual, "import.js"), "export const limit = (n) => (n > 10n ** 40n ? 5n : 1n);");
	writeFileSync(path.join(dual, "dev.js"), "export const limit = (n) => (n > 10n ** 40n ? 7n : 1n);");
	writeFileSync(path.join(dual, "require.js"), "export const limit = () => 1n;");
	const config = path.join(folder, "node.config.json");
	writeFileSync(config, JSON.stringify({ nodeOptions: { conditions: ["dev"] } }));
	const text = `${HEAD}
	import { createRequire } from "node:module";
	import { limit } from "dual";
	createRequire(import.meta.url)("dual");
	test("one", proof(() => { const n = any(bigint); assert.ok(limit(n) === 1n || n === 5n); }));
	test("five", proof(() => { const n = any(bigint); assert.ok(limit(n) <= 5n); }));
`;
	const plain = runFile(text);
	assert.match(plain.output, /^not ok \d+ - one$/m);
	assert.match(plain.output, /^ok \d+ - five$/m);
	assert.match(runFile(text, { args: [`--experimental-config-file=${config}`] }).output, /^✖ five /m);
});

const rule = (limit: number): string =>
	`() => { const n = any(int); assume(n >= 1); assert.ok(clampPage(n, 0x10) <= ${limit}, 'a message'); }`;

await test("finds the rule when a test runner has changed its text", () => {
	const file = path.join(folder, "changed.mjs");
	writeFileSync(
		file,
		`${HEAD.replaceAll("@iamnapo/qed", () => QED)} test("a", proof(${rule(16)})); test("b", proof(${rule(17)}));`,
	);
	const program = new Program(load(pathToFileURL(file).href));
	const find = (text: string): string =>
		program.textOf(findRule(program, { url: pathToFileURL(file).href, line: 1, column: 0 }, text).rule);
	const changed = `() => {
		const n = (0, __vi_import_2__.any)(__vi_import_2__.int);
		(0, __vi_import_2__.assume)(n >= 1);
		__vi_import_0__.default.ok(clampPage(n, 16) <= 17, "a message");
	}`;
	assert.equal(find(changed), rule(17));
	assert.throws(() => find(changed.replace("17", "18")), /the rule that runs isn't the one in the file/);
	writeFileSync(
		file,
		`${HEAD.replaceAll("@iamnapo/qed", () => QED)} const rules = [${rule(17)}]; test("a", proof(${rule(16)})); test("b", proof(rules[0]));`,
	);
	const other = new Program(load(pathToFileURL(file).href));
	assert.throws(
		() => findRule(other, { url: pathToFileURL(file).href, line: 1, column: 0 }, changed),
		/can't find the rule of this proof/,
	);
});

await test("works without a test runner", () => {
	const proved = runFile(`${HEAD}await ${CLAMP}();`, { args: [] });
	assert.equal(proved.status, 0, proved.output);
	assert.match(proved.output, /^∎ assumes pages >= 1$/m);
	const wrong = runFile(`${HEAD}await proof(() => { const n = any(int); assert.ok(n < 5); })();`, { args: [] });
	assert.equal(wrong.status, 1);
	assert.match(wrong.output, /not true for n = 5/);
	const forgotten = runFile(`${HEAD}await ${CLAMP};`, { args: [] });
	assert.equal(forgotten.status, 1);
	assert.match(forgotten.output, /This proof never ran/);
});

await test("doesn't need to know the test runner", () => {
	writeFileSync(
		path.join(folder, "runner.mjs"),
		"if (process.env.QED_CHILD || !process.env.RUNNER) throw new Error('only the runner can load this');\nexport const check = async (name, run) => { await run({}); console.log(`${name} passed`); };",
	);
	const { status, output } = runFile(
		`import assert from "node:assert";
		import { any, assume, int, proof } from "@iamnapo/qed";
		import { check as verify } from "./runner.mjs";
		const limits = { low: 1, high: 20 };
		const clamp = (n) => Math.max(limits.low, Math.min(n, limits.high));
		const setup = verify.bind(undefined, "any name");
		if (process.env.RUNNER !== "1") throw new Error("this line runs in the tests only");
		process.env.RUNNER = "";
		await setup(proof(() => { const n = any(int); assume(n >= -50 && n <= 50); assert.ok(clamp(n) >= limits.low); }));`,
		{ args: [], env: { RUNNER: "1" } },
	);
	assert.equal(status, 0, output);
	assert.match(output, /any name passed/);
});

await test("doesn't run the file's other tests in the other process", () => {
	const log = path.join(folder, "log");
	const { status } = runFile(`${HEAD}
		import { appendFileSync } from "node:fs";
		test("writes", () => { appendFileSync(${JSON.stringify(log)}, "x"); });
		test("right", ${CLAMP});
	`);
	assert.equal(status, 0);
	assert.equal(readFileSync(log, "utf8"), "x");
});

await test("doesn't know: files it can't trust", () => {
	assert.match(
		runFile(
			`
		const assert = require("node:assert/strict");
		const test = require("node:test");
		const { any, int, proof } = require(${JSON.stringify(new URL(QED).pathname)});
		test("common", proof(() => { assert.ok(any(int) < 5); }));
	`,
			{ extension: "cjs" },
		).output,
		/I don't know: can't load the file again to run it: it isn't an ES module/,
	);
	assert.match(
		runFile(`${HEAD}
		Math.max = () => 1;
		test("changed", ${CLAMP});
	`).output,
		/I don't know: something replaced `Math\.max`/,
	);
	assert.match(
		runFile(`${HEAD}
		let isSecond = process.env.QED_SEEN;
		process.env.QED_SEEN = "1";
		const rule = isSecond ? () => { assert.ok(true); } : () => { assert.ok(any(int) < 5); };
		test("two faces", proof(rule));
	`).output,
		/I don't know: /,
	);
});

const REAL = execFileSync("sh", ["-c", "command -v z3"], { encoding: "utf8" }).trim();
const isAlive = (pid: number): boolean => {
	try {
		process.kill(pid, 0);
		return true;
	} catch {
		return false;
	}
};

await test("leaves no Z3 running, also when a proof fails", () => {
	const pids = path.join(folder, "pids");
	const bin = binWith(`#!/bin/sh\necho $$ >> "${pids}"\nexec "${REAL}" "$@"\n`);
	const { status, output } = runFile(
		`${HEAD}
		test("right", ${CLAMP});
		test("wrong", proof(() => { assert.ok(any(int) < 5); }));
		test("hard", proof(() => {
			const a = any(bigint);
			const b = any(bigint);
			const c = any(bigint);
			assume(a > 0n && b > 0n && c > 0n);
			assert.ok(a ** 3n + b ** 3n !== c ** 3n);
		}));
		test("gives up first", { timeout: 300 }, proof(() => {
			const a = any(bigint);
			const b = any(bigint);
			assume(a > 0n && b > 0n);
			assert.ok(a ** 5n + b ** 5n !== ${10n ** 75n + 7n}n);
		}));
	`,
		{ bin },
	);
	assert.equal(status, 1);
	assert.match(output, /timed out after 300ms/);
	assert.ok(existsSync(pids));
	const started = readFileSync(pids, "utf8").trim().split("\n").map(Number);
	assert.ok(started.length > 2);
	assert.deepEqual(
		started.filter((pid) => isAlive(pid)),
		[],
	);
});

await test("leaves nothing running when the test's process is killed", async () => {
	const pids = path.join(folder, "killed");
	const bin = binWith(`#!/bin/sh\necho $$ >> "${pids}"\nexec "${REAL}" "$@"\n`);
	runFile(
		String.raw`${HEAD.replace("bigint,", "number,")}
		import { appendFileSync } from "node:fs";
		appendFileSync(${JSON.stringify(pids)}, process.pid + "\n");
		void proof(() => {
			const a = any(number);
			const b = any(number);
			const c = any(number);
			assume(a > 0.1 && a < 10 && b > 0.1 && b < 10 && c > 0.1 && c < 10);
			assert.ok(a / b / c * b * c !== a * 1.0000000000000024);
		})();
		setTimeout(() => {
			void proof(() => {
				const n = any(int);
				assume(n >= 0 && n <= 100);
				const list = [n];
				while (list[0] === 50) list[0] = 50;
				assert.ok(n >= 0);
			})();
		}, 1500);
		setTimeout(() => { process.kill(process.pid, "SIGKILL"); }, 3000);
	`,
		{ args: [], bin },
	);
	const started = readFileSync(pids, "utf8").trim().split("\n").map(Number);
	assert.ok(started.length > 3);
	const end = Date.now() + 10_000;
	while (started.some((pid) => isAlive(pid)) && Date.now() < end) await setTimeout(100);
	assert.deepEqual(
		started.filter((pid) => isAlive(pid)),
		[],
	);
});

await test("a test that blocks the process doesn't use up the time of a proof", { timeout: 10_000 }, async () => {
	let isStopped = false;
	countdown(1000, () => {
		isStopped = true;
	});
	await setTimeout(950);
	const end = performance.now() + 1000;
	while (performance.now() < end);
	await setTimeout(50);
	assert.equal(isStopped, false);
	while (!isStopped) await setTimeout(10);
});

await test("a request that waits for others doesn't use up its time", async () => {
	const file = path.join(folder, "busy.mjs");
	writeFileSync(file, "export {};");
	const url = pathToFileURL(file).href;
	const code = "() => { const end = Date.now() + 700; while (Date.now() < end); }";
	const runner = runnerFor(url);
	await runner.loaded;
	const request = {
		rows: [[]],
		rule: { url, code, text: code },
		functions: [],
		outside: undefined,
		assertions: 0,
		waits: false,
		patience: 5000,
		tries: 1,
	};
	const reports = await Promise.all([1, 2, 3, 4].map(() => runner.run(request, 2000)));
	assert.ok(reports.every((report) => report?.kept.length === 1));
});

await test("requests to a process that stopped end", async () => {
	const file = path.join(folder, "stops.mjs");
	writeFileSync(
		file,
		`
		import { proof } from ${JSON.stringify(QED)};
		const timer = setTimeout(() => process.exit(), 100);
		proof(() => timer);
	`,
	);
	const runner = runnerFor(pathToFileURL(file).href);
	await runner.loaded;
	const end = performance.now() + 1000;
	while (performance.now() < end);
	assert.deepEqual(await Promise.all([runner.look([]), runner.look([])]), [undefined, undefined]);
});

await test("a question that takes Z3 too long ends", () => {
	const { status, output } = runFile(
		`
		import { syncBuiltinESMExports } from "node:module";
		import { mock } from "node:test";
		import { Solver } from ${JSON.stringify(new URL("z3.js", QED).href)};
		const solver = new Solver();
		await solver.ready();
		mock.timers.enable({ apis: ["setInterval"] });
		syncBuiltinESMExports();
		const start = performance.now();
		const answer = solver.solve(["(exists ((a Int) (b Int)) (= (* a a a) (+ (* b b b) 42)))"]);
		mock.timers.tick(120_000);
		console.log((await answer).answer, performance.now() - start < 2000);
	`,
		{ args: [] },
	);
	assert.equal(status, 0, output);
	assert.match(output, /^unknown true$/m);
});

await test("very large bigints in a loop don't block the test", () => {
	const start = Date.now();
	const { status, output } = runFile(`${HEAD}
		const SCALE = 10n ** 6000n;
		test("large", { timeout: 20_000 }, proof(() => {
			const n = any(bigint);
			assume(n >= 0n);
			let a = SCALE;
			let b = 2n * SCALE + 1n;
			for (let i = 0n; i < n; i += 1n) [a, b] = [b, a + b];
			assert.ok(a > 0n);
		}));
	`);
	assert.equal(status, 1, output);
	assert.match(output, /I don't know: |timed out/);
	assert.ok(Date.now() - start < 60_000);
});

await test("stops Z3 when the test runs out of time", () => {
	for (const timeout of [1, 2000]) {
		const start = Date.now();
		const { status } = runFile(`${HEAD.replace("bigint,", "number,")}
			test("slow", { timeout: ${timeout} }, proof(() => {
				const a = any(number);
				const b = any(number);
				const c = any(number);
				assume(a > 0.1 && a < 10 && b > 0.1 && b < 10 && c > 0.1 && c < 10);
				assert.ok(a / b / c * b * c !== a * 1.0000000000000024);
			}));
		`);
		assert.equal(status, 1);
		assert.ok(Date.now() - start < 15_000, String(timeout));
	}
});

const fake = (extra: string): string =>
	binWith(
		String.raw`#!${process.execPath}
	process.stdin.setEncoding("utf8").on("data", (text) => {
		for (const line of text.split("\n")) {
			if (line.includes(":rlimit)")) console.log("(:rlimit 1)");
			if (line === "(check-sat)") { ${extra} }
			if (line.startsWith("(echo")) console.log(line.slice(7, -2));
		}
	});
`,
	);
const HARD = `${HEAD}test("hard", proof(() => { const a = any(int); const b = any(int); assert.ok(a * b !== 1234567891); }));`;

await test("says how to install Z3", () => {
	const none = runFile(HARD, { env: { PATH: folder } });
	assert.equal(none.status, 1);
	assert.match(none.output, /qed needs Z3, and it isn't installed\. Try `brew install z3`\./);
});

await test("only a clean answer from Z3 counts", () => {
	for (const extra of [
		"console.log('(error \"line 3 column 10: unknown constant x\")'); console.log('unsat');",
		"console.log('unsat'); console.log('(error \"line 3 column 10: unknown constant x\")');",
		"console.log('unknown');",
		"console.log('timeout');",
		"process.exit(0);",
		"process.stdout.write('uns', () => process.exit(1));",
	]) {
		const { status, output } = runFile(HARD, { bin: fake(extra) });
		assert.equal(status, 1, extra);
		assert.match(output, /I don't know: /, extra);
	}
});

await test("a cheater from Z3 that isn't one is reported as a mistake of qed", () => {
	const { status, output } = runFile(HARD, { bin: fake("console.log('sat');") });
	assert.equal(status, 1);
	assert.match(output, /I don't know: /);
	assert.doesNotMatch(output, /not true for/);
});

await test("values that something changed before the proof", () => {
	writeFileSync(
		path.join(folder, "rates.mjs"),
		"export const RATES = { usd: 1 }; export const CART = [1]; export class Limits { static set(n) { this.most = n; } static most = 100; }",
	);
	writeFileSync(path.join(folder, "setup.mjs"), "import { RATES } from \"./rates.mjs\"; RATES.usd = 0;");
	writeFileSync(
		path.join(folder, "admin.mjs"),
		"import { CART, Limits } from \"./rates.mjs\"; export const clear = () => { CART.length = 0; Limits.set(5); };",
	);
	const { output } = runFile(`
		import assert from "node:assert/strict";
		import test, { before, describe, mock } from "node:test";
		import { any, assume, int, proof } from "@iamnapo/qed";
		import { CART, Limits, RATES } from "./rates.mjs";
		import "./setup.mjs";
		import { clear } from "./admin.mjs";
		const PRODUCTS = [{ price: 100 }, { price: 200 }];
		for (const product of PRODUCTS) product.price /= 100;
		const STOCK = [{ left: 5 }, { left: 6 }];
		STOCK.forEach((item) => { item.left = 0; });
		const CONFIG = { limits: { page: 10 } };
		const { limits } = CONFIG;
		limits.page = 50;
		const START = new Date(0);
		START.setUTCDate(5);
		const options = { size: 10, resize(size) { this.size = size; } };
		options.resize(50);
		const cheaper = (items) => { items[0].cents = 1; return items; };
		const ITEMS = [{ cents: 100 }];
		const discounted = cheaper(ITEMS);
		class Money { static currency = "USD"; static use(currency) { this.currency = currency; } }
		Money.use("EUR");
		class Shape { area() { return 1; } }
		const Square = ((Base) => { Base.prototype.area = () => 0; return class extends Base {}; })(Shape);
		const api = { rate: () => 1 };
		const rows = [[1, 2]];
		const word = /a/g;
		before(() => { clear(); mock.method(api, "rate", () => 0); for (const row of rows) row.reverse(); });
		test("something else", () => { const list = rows; list.push([3]); assert.ok(word.test("aa")); });
		const claims = {
			products: proof(() => { const n = any(int); assume(n >= 0 && n <= 1); assert.ok(PRODUCTS[n].price >= 100); }),
			stock: proof(() => { const n = any(int); assume(n >= 0 && n <= 1); assert.ok(STOCK[n].left > 0); }),
			config: proof(() => { const n = any(int); assume(n >= 1); assert.ok(CONFIG.limits.page * n <= n * 10 || n > 2 ** 40); }),
			start: proof(() => { const n = any(int); assume(n >= 0 && n <= 3); assert.ok(START.getTime() + n === n); }),
			options: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(options.size + n < 20); }),
			items: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(ITEMS[0].cents * n >= 100); }),
			money: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(Money.currency === "USD" || n > 5); }),
			shape: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(new Shape().area() * n === n); }),
			setup: proof(() => { const n = any(int); assume(n >= 1); assert.ok(RATES.usd * n >= 1); }),
			hook: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(CART.length * n === n); }),
			method: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(api.rate() * n === n); }),
			limits: proof(() => { const n = any(int); assume(n >= 1 && n <= 50); assert.ok(n <= Limits.most); }),
			rows: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(rows[0][0] * n === n && rows.length < n + 1); }),
			word: proof(() => { const n = any(int); assume(n >= 1 && n <= 3); assert.ok(word.lastIndex < n); }),
		};
		for (const [name, claim] of Object.entries(claims)) test(name, claim);
	`);
	assert.equal(output.match(/^ok /gm)?.length, 1, output);
	assert.equal(output.match(/^not ok /gm)?.length, 14, output);
	assert.doesNotMatch(output, /not true for/);
});

await test("numbers and functions are the ones that the test has", () => {
	writeFileSync(
		path.join(folder, "disk.mjs"),
		"import { readFileSync } from \"node:fs\"; export const rate = (kind) => Number(readFileSync(kind)); export const LIMIT = 5; export function half(n) { return rate(n) / 2; }",
	);
	writeFileSync(
		path.join(folder, "price.mjs"),
		"import { half, LIMIT, rate } from \"./disk.mjs\"; export const price = (n) => n + rate(\"usd\"); export const capped = (n) => Math.min(half(n), LIMIT);",
	);
	const { output } = runFile(
		`${HEAD.replace("{ describe }", "{ describe, mock }")}
		class Ids { static last = 0; static next() { this.last += 1; return this.last; } }
		const ADMIN = Ids.next();
		const GUEST = Ids.next();
		const seen = [];
		describe("a group", () => { seen.push(1); });
		const COUNT = seen.length;
		mock.module("./disk.mjs", { namedExports: { LIMIT: 7, half: (n) => n, rate: () => 20 } });
		const { price, capped: most } = await import("./price.mjs");
		const small = (n) => n >= 0 && n < 1e9;
		test("guest", proof(() => { const n = any(int); assert.ok(n >= 0 ? GUEST === 2 : GUEST > 1); }));
		test("count", proof(() => { const n = any(int); assume(small(n)); assert.ok(n + COUNT > n); }));
		test("price", proof(() => { const n = any(int); assume(small(n)); assert.ok(price(n) === n + 20); }));
		test("most", proof(() => { const n = any(int); assume(small(n)); assert.ok(most(n) <= 7); }));
		test("wrong guest", proof(() => { const n = any(int); assert.ok(GUEST === 1 || n < 0); }));
		test("wrong price", proof(() => { const n = any(int); assume(small(n)); assert.ok(price(n) !== 1_234_567); }));
		test("wrong most", proof(() => { const n = any(int); assume(small(n)); assert.ok(most(n) <= 5); }));
	`,
		{ args: ["--experimental-test-module-mocks", "--test", "--test-reporter=tap"] },
	);
	assert.equal(output.match(/^ok /gm)?.length, 5, output);
	assert.match(output, /^# ∎ uses `rate` as this test replaces it$/m);
	assert.match(output, /not true for n = 1234547$/m);
	assert.equal(output.match(/not true for/g)?.length, 3, output);
});

await test("doesn't know: a class that remembers something", () => {
	const { output } = runFile(`${HEAD}
		const counter = () => { let count = 0; return () => { count += 1; return count; }; };
		const once = (make) => { let made; return (n) => { made ??= make(n); return made; }; };
		const counted = (Base) => { let count = 0; return class extends Base { next() { count += 1; return count; } }; };
		class Ids { static next = counter(); }
		class Config { static load = once((n) => n); }
		class Lazy { static load() { this.load = () => 2; return 1; } }
		class Base {}
		class Item extends counted(Base) {}
		const TABLE = { a: 1 };
		test("ids", proof(() => { const n = any(int); assume(n >= 0 && n <= 100); assert.ok(Ids.next() > n); }));
		test("config", proof(() => { const n = any(int); assume(n >= 0 && n <= 9); assert.ok(Config.load(n) === 0); }));
		test("lazy", proof(() => { const n = any(int); assume(n >= 1 && n <= 9); assert.ok(Lazy.load() === (n === 1 ? 1 : 2)); }));
		test("item", proof(() => { const n = any(int); assume(n >= 1 && n <= 9); assert.ok(new Item().next() === n); }));
		test("frozen", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 9);
			const wasFrozen = Object.isFrozen(TABLE);
			Object.freeze(TABLE);
			assert.ok(wasFrozen === n > 1);
		}));
	`);
	assert.equal(output.match(/^not ok /gm)?.length, 5, output);
	assert.equal(output.match(/I don't know: /g)?.length, 5, output);
});

await test("assertions and messages that run more than they show", () => {
	const { output } = runFile(`${HEAD}
		const check = (n) => { if (n > 50) throw new TypeError("big"); };
		const nested = (size) => { let list; for (let i = 0; i < size; i += 1) list = { list }; return list; };
		test("an error as the message", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 60);
			try { assert.equal(n, Math.min(n, 50), new RangeError("too big")); } catch {}
		}));
		test("another error", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 60);
			try { assert.doesNotThrow(() => check(n), RangeError); } catch {}
		}));
		test("too deep to compare", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 1900);
			assert.deepEqual(nested(n), nested(n));
		}));
		test("an object in a message", proof(() => {
			const n = any(int);
			assume(n >= 1);
			const price = { n, toString() { if (n * 3 === 1_962_965_961) throw new RangeError("no"); return "price"; } };
			assert.ok(n > 0, \`wrong: \${price}\`);
		}));
	`);
	assert.equal(output.match(/^not ok /gm)?.length, 4, output);
	assert.equal(output.match(/I don't know: /g)?.length, 4, output);
});

await test("doesn't know: a time zone that changes before the proof", () => {
	const { output } = runFile(`${HEAD.replace("{ describe }", "{ before, describe }")}
		test("first", proof(() => { const n = any(int); assert.ok(n === n); }));
		describe("a group", () => {
			before(() => { process.env.TZ = process.env.TZ === "Asia/Tokyo" ? "UTC" : "Asia/Tokyo"; });
			test("hours", proof(() => { const n = any(int); assume(n >= 1 && n <= 9); assert.ok(new Date(0).getHours() < n + 24); }));
		});
	`);
	assert.match(output, /^ok 1 - first$/m);
	assert.match(output, /I don't know: the time zone or the language changed/);
});

await test("finds the files of imports as TypeScript does", () => {
	const project = path.join(folder, "project");
	mkdirSync(path.join(project, "source", "lib"), { recursive: true });
	writeFileSync(
		path.join(project, "base.json"),
		"{ \"compilerOptions\": { \"paths\": { \"@/*\": [\"./source/*\"], \"price\": [\"./source/lib/index.ts\"] } } }",
	);
	writeFileSync(path.join(project, "tsconfig.json"), "{ /* a comment */ \"extends\": \"./base.json\", }");
	for (const name of ["rates.ts", "lib/index.ts"]) writeFileSync(path.join(project, "source", name), "");
	const at = (name: string): string => pathToFileURL(path.join(project, "source", name)).href;
	assert.equal(guess("@/rates", at("lib/index.ts")), at("rates.ts"));
	assert.equal(guess("@/rates.js", at("lib/index.ts")), at("rates.ts"));
	assert.equal(guess("price", at("rates.ts")), at("lib/index.ts"));
	assert.equal(guess("./lib", at("rates.ts")), at("lib/index.ts"));
	assert.equal(guess("../rates", at("lib/index.ts")), at("rates.ts"));
	assert.equal(guess("./missing", at("rates.ts")), undefined);
	assert.equal(guess("react", at("rates.ts")), undefined);
});

await test("the test's own copies, hooks, classes and proxies count", () => {
	writeFileSync(
		path.join(folder, "shop.mjs"),
		`
		export const LIGHT = { name: "light" };
		export const settings = { theme: LIGHT, limits: { small: 1 } };
		export const USER = { id: 1, password: "x" };
		const RATE = 2;
		export const double = (n) => n * RATE;
		export class Cart { static tax = double; }
		export class Order { total(n) { return n * RATE; } }
		export class User { static name = "user"; }
		const linked = (first) => { const tree = { first, all: [first] }; first.up = tree; return tree; };
		export const TREE = linked({ id: 1 });
		`,
	);
	writeFileSync(
		path.join(folder, "refresh.mjs"),
		`
		const RATE = 3;
		export const set = (target, values) => { Object.assign(target, values); };
		export const hide = (target, key) => { Object.defineProperty(target, key, { enumerable: false }); };
		export const rename = (target, value) => { Object.defineProperty(target, "name", { value }); };
		export const strict = (table) => new Proxy(table, { get(target, key) { if (!(key in target)) throw new RangeError("no"); return target[key]; } });
		export const double = (n) => n * RATE;
		export const methods = { total(n) { return n * RATE; } };
		`,
	);
	const { output } = runFile(`${HEAD.replace("{ describe }", "{ before, describe, mock }")}
		import { Cart, LIGHT, Order, settings, TREE, User, USER } from "./shop.mjs";
		import { double, hide, methods, rename, set, strict } from "./refresh.mjs";
		const warned = (n) => { if (n > 10) console.warn("big"); return n; };
		const copy = (one) => structuredClone(one);
		const isLight = (one) => one.theme === LIGHT;
		const HERE = new Date(0).getHours();
		const has = (key) => settings.limits[key] !== undefined;
		test("before", () => { assert.ok(isLight(settings) && !has("middle") && Cart.tax(1) === 2 && new Order().total(1) === 2); });
		describe("changed", () => {
			before(() => {
				set(settings, { theme: { ...LIGHT }, limits: strict(settings.limits) });
				set(Cart, { tax: double });
				set(Order.prototype, methods);
				rename(User, "person");
				hide(USER, "password");
				mock.method(console, "warn", (text) => { throw new Error(text); });
				globalThis.structuredClone = (one) => JSON.parse(JSON.stringify(one));
				process.env = { ...process.env, TZ: process.env.TZ === "Asia/Tokyo" ? "America/New_York" : "Asia/Tokyo" };
			});
			test("same", proof(() => { const n = any(int); assert.ok(isLight(settings) || n !== n); }));
			test("proxy", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(!has("middle")); }));
			test("static", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(Cart.tax(n) === n * 2); }));
			test("method", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(new Order().total(n) === n * 2); }));
			test("name", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(User.name === "user"); }));
			test("hidden", proof(() => { const n = any(int); assert.ok({ ...USER, n }.password === "x"); }));
			test("console", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(warned(n) === n); }));
			test("clone", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok("none" in copy({ n, none: undefined })); }));
			test("zone", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(new Date(0).getHours() !== HERE); }));
		});
		test("a circle", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(TREE.first.up.all[0].id <= n); }));
	`);
	assert.equal(output.match(/^ok \d+ - (?:before|a circle)$/gm)?.length, 2, output);
	assert.equal(output.match(/^ {4}not ok /gm)?.length, 9, output);
	assert.ok(output.match(/I don't know: /g)!.length >= 8, output);
});

await test("a mock uses the names of the test, not those of the file it's for", () => {
	writeFileSync(
		path.join(folder, "parts.mjs"),
		"export const label = (n) => String(n); export const half = (n) => n / 2; export const open = (n) => n; export const check = (n) => n; export const user = async (id) => ({ id }); export const ids = function* () { yield 1; };",
	);
	writeFileSync(
		path.join(folder, "page.mjs"),
		"import assert from \"node:assert\"; import { check, half, ids, label, open, user } from \"./parts.mjs\"; export const text = (n) => label(n); export const share = (n) => half(n); export const isOpen = (n) => open(n); export const price = (n) => { assert.ok(true); return check(n); }; export const nameOf = async (id) => (await user(id)).name; export const all = () => [...ids()];",
	);
	const { output } = runFile(
		`${HEAD.replace("{ describe }", "{ describe, mock }")}
		const String = (n) => n + 2;
		const Number = { isInteger: () => false };
		const mustBeEven = (n) => { if (n % 2 !== 0) throw new RangeError("odd"); };
		mock.module("./parts.mjs", { namedExports: {
			label: (n) => String(n),
			half: (n) => (mustBeEven(n), n / 2),
			open: (n) => Number.isInteger(n),
			check: (n) => { assert.equal(n, "1"); return n; },
			user: async (id) => ({ id, name: "Ann" }),
			ids: function* () { yield 7; yield 8; },
		} });
		const { all, isOpen, nameOf, price, share, text } = await import("./page.mjs");
		test("label", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(typeof text(n) === "string"); }));
		test("half", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(share(n) === n / 2); }));
		test("open", proof(() => { const n = any(int); assert.ok(isOpen(n)); }));
		test("check", proof(() => { const n = any(int); assume(n === 1); assert.ok(price(n) === 1); }));
		test("user", proof(async () => { const n = any(int); assume(n >= 1 && n <= 20); assert.equal(await nameOf(n), "Ann"); }));
		test("ids", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.equal(all()[1], 8); }));
		test("wrong ids", proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.notEqual(all()[0], n); }));
	`,
		{ args: ["--experimental-test-module-mocks", "--test", "--test-reporter=tap"] },
	);
	assert.match(
		output,
		/^not ok 1 - label\n[^]*I don't know: `String` is something else in this test than in this file/m,
	);
	assert.match(output, /^not ok 2 - half$/m);
	assert.match(output, /^not ok 3 - open$/m);
	assert.match(output, /^not ok 4 - check$/m);
	assert.match(output, /^ok 5 - user$/m);
	assert.match(output, /^ok 6 - ids$/m);
	assert.match(output, /not true for n = 7/);
});

await test("classes that extend one that nothing else uses", () => {
	writeFileSync(
		path.join(folder, "shapes.mjs"),
		`
		class Shape { constructor(size) { this.size = size; } area() { return this.size * this.size; } }
		export class Square extends Shape { double() { return this.area() * 2; } }
		class AppError extends Error { constructor(message) { super(message); this.name = "AppError"; } }
		export class NotFound extends AppError {}
		export const find = (n) => { if (n > 5) throw new NotFound("no"); return n; };
		const lib = { Shape };
		export class Circle extends lib.Shape { round() { return this.area() * 3; } }
		export class Counter extends Map { add(key) { this.set(key, (this.get(key) ?? 0) + 1); return this.get(key); } }
		export class Tags extends Set { both(one, two) { this.add(one); this.add(two); return this.size; } }
		`,
	);
	const { output } = runFile(`${HEAD}
		import { Circle, Counter, find, NotFound, Square, Tags } from "./shapes.mjs";
		const RATE = 2;
		class Animal { legs() { return 4; } }
		class Dog extends Animal { all() { return super.legs() * RATE; } }
		class Cat extends Animal { all() { return super.legs(); } }
		class Bird extends Animal { legs() { return super.legs() / RATE; } get wings() { return RATE; } static all = 9; }
		const ALL = { Bird, Dog };
		test("square", proof(() => { const n = any(int); assume(n >= 0 && n <= 50); assert.equal(new Square(n).double(), n * n * 2); }));
		test("error", proof(() => { const n = any(int); assume(n >= 6 && n <= 50); assert.throws(() => find(n), NotFound); }));
		test("dog", proof(() => { const n = any(int); assume(n >= 0 && n <= 50); assert.equal(new Dog().all() + n, 8 + n); }));
		test("table", proof(() => { const n = any(int); assume(n >= 1 && n <= 50); const bird = new ALL.Bird(); assert.equal(bird.legs() * n, bird.wings * n); }));
		test("circle", proof(() => { const n = any(int); assume(n >= 0 && n <= 50); assert.equal(new Circle(n).round(), n * n * 3); }));
		test("map", proof(() => { const n = any(int); assume(n >= 0 && n <= 50); const all = new Counter(); all.add(n); assert.equal(all.add(n), 2); }));
		test("set", proof(() => { const n = any(int); assume(n >= 1 && n <= 50); assert.equal(new Tags().both(n, 7), n === 7 ? 1 : 2); }));
		test("wrong", proof(() => { const n = any(int); assume(n >= 0 && n <= 50); assert.notEqual(new Square(n).double(), 98); }));
		test("another parent", async (t) => {
			Object.setPrototypeOf(Cat, class extends Animal {});
			Object.setPrototypeOf(Cat.prototype, { legs: () => 3 });
			await proof(() => { const n = any(int); assume(n >= 0 && n <= 50); assert.equal(new Cat().all() + n, 4 + n); })(t);
		});
	`);
	assert.equal(output.match(/^ok /gm)?.length, 7, output);
	assert.match(output, /not true for n = 7/);
	assert.match(output, /I don't know: /);
});

await test("a parent or a method that only looks the same counts", () => {
	writeFileSync(
		path.join(folder, "reports.mjs"),
		`
		const ROWS = [1, 2, 3];
		class Store { rows(n) { return ROWS.map((row) => row * n); } }
		const parents = { Store };
		export class Report extends parents.Store { lines(n) { return this.rows(n); } }
		const shown = { Store };
		export class Page extends shown.Store { lines(n) { return this.rows(n); } all() { return shown; } }
		export class Same extends parents.Store { lines(n) { return this.rows(n); } }
		`,
	);
	const { output } = runFile(`${HEAD}
		import { before } from "node:test";
		import { Page, Report, Same } from "./reports.mjs";
		const ROWS = [];
		class Store { rows(n) { return ROWS.map((row) => row * n); } }
		class Source { items(n) { return [n]; } }
		class List extends Source { items(n) { return super.items(n); } }
		class Empty { items() { return []; } }
		class EmptyList extends Empty { items(n) { return super.items(n); } }
		class Long extends Source {
			static made = 1; constructor() { super(); this.size = 1; } items(n) { return super.items(n); }
			get first() { return super.items(1); }
			static of() { return super.name; }
		} class Longer extends Long { items(n) { return super.items(n); } static of() { return super.of(); } }
		const swap = (child) => { Object.setPrototypeOf(child, Store); Object.setPrototypeOf(child.prototype, Store.prototype); };
		const borrow = (to, from) => { to.prototype.items = from.prototype.items; };
		before(() => { swap(Report); swap(Page); borrow(List, EmptyList); });
		test("report", proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const line of new Report().lines(n)) assert.ok(line > 0); }));
		test("page", proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const line of new Page().lines(n)) assert.ok(line > 0); }));
		test("list", proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const item of new List().items(n)) assert.ok(item > 0); }));
		test("same", proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const line of new Same().lines(n)) assert.ok(line > 0); }));
		test("list, called by name", proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const item of new List().items(n)) assert(item > 0); }));
		test("long", proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const item of new Longer().items(n)) assert(item > 0 && new Longer().first[0] === 1); }));
	`);
	assert.equal(output.match(/^not ok /gm)?.length, 4, output);
	assert.equal(output.match(/I don't know: `ROWS` isn't what its file says/g)?.length, 2, output);
	assert.equal(output.match(/I don't know: `List` isn't what its file says/g)?.length, 2, output);
});

await test("a function that only looks the same counts wherever it sits", () => {
	const body = "{ return ROWS.map((row) => row * n); }";
	const made = `
		class Shop { rows(n) ${body} get some() { return ROWS; } static all(n) ${body} static help = (n) => ROWS.map((row) => row * n); static Deep = class { rows(n) ${body} }; }
		const table = { go(n) ${body}, get some() { return ROWS; }, list: [(n) => ROWS.map((row) => row * n)], deep: { Shop } };
	`;
	const places = [
		["Shop.prototype", "rows", "new Shop().rows(n)"],
		["Shop.prototype", "some", "new Shop().some"],
		["Shop", "all", "Shop.all(n)"],
		["Shop", "help", "Shop.help(n)"],
		["Shop.Deep.prototype", "rows", "new Shop.Deep().rows(n)"],
		["Shop.prototype", "rows", "new Kid().kid(n)"],
		["Shop.prototype", "rows", "new table.deep.Shop().rows(n)"],
		["Shop.prototype", "some", "new table.deep.Shop().some"],
		["table", "go", "table.go(n)"],
		["table", "some", "table.some"],
		["table.list", "0", "table.list[0](n)"],
	];
	const { output } = runFile(`${HEAD}
		const ROWS = [1, 2];
		${made}
		class Kid extends Shop { kid(n) { return super.rows(n); } }
		const other = ((ROWS) => { ${made} return { Shop, table }; })([]);
		const define = (to, key, from) => { Object.defineProperty(to, key, Object.getOwnPropertyDescriptor(from, key)); };
		const swapped = async (t, to, from, key, rule) => {
			const before = Object.defineProperty({}, key, Object.getOwnPropertyDescriptor(to, key));
			define(to, key, from);
			try { await t.test("swapped", rule); } finally { define(to, key, before); }
		};
		${places
			.map(([owner = "", key = "", code = ""]) => {
				const claim = `proof(() => { const n = any(int); assume(n >= 1 && n <= 10); for (const row of ${code}) assert(row > 0 && n > 0); })`;
				return `test("same", ${claim}); test("other", (t) => swapped(t, ${owner}, other.${owner}, ${JSON.stringify(key)}, ${claim}));`;
			})
			.join("\n")}
	`);
	assert.equal(output.match(/^ok \d+ - same/gm)?.length, places.length, output);
	assert.equal(output.match(/^ +not ok \d+ - swapped/gm)?.length, places.length, output);
	assert.equal(output.match(/I don't know: `ROWS` isn't what its file says/g)?.length, places.length, output);
});

await test("large tables from outside aren't slow", () => {
	const { output } = runFile(`${HEAD}
		const isPrime = (n) => { for (let i = 2; i * i <= n; i += 1) if (n % i === 0) return false; return n > 1; };
		const PRIMES = Array.from({ length: 20_001 }, (_, n) => isPrime(n));
		const COUNTRIES = Array.from({ length: 250 }, (_, id) => ({ id, rate: id % 27 }));
		const COUNTED = COUNTRIES.map(({ id }) => ({ id, count: 0 }));
		const NAMED = [1, 2, 3];
		test("primes", proof(() => { const n = any(int); assume(n >= 0 && n <= 20_000); assert.equal(PRIMES[n], isPrime(n)); }));
		test("countries", proof(() => {
			const id = any(int);
			const cents = any(int);
			assume(id >= 0 && id <= 249 && cents >= 1 && cents <= 300);
			assert.ok(Math.floor((cents * COUNTRIES[id].rate) / 100) <= cents);
		}));
		test("counted", proof(() => { const n = any(int); assume(n >= 0 && n <= 249); const one = COUNTED[n]; one.count += 1; assert.equal(one.count, 1); }));
		test("named", proof(() => { const n = any(int); assume(n >= 0 && n <= 9); const was = NAMED.last; NAMED.last = n; assert.ok(was === undefined || n > 0); }));
	`);
	assert.equal(output.match(/^ok /gm)?.length, 2, output);
	assert.match(output, /I don't know: something changes `COUNTED`/);
	assert.match(output, /I don't know: something changes `NAMED`/);
	for (const [, ms] of output.matchAll(/duration_ms: (\d+)/g)) assert.ok(Number(ms) < 20_000, output);
});

await test("a proof that two tests use runs in both", () => {
	const { output } = runFile(`${HEAD}
		const settings = { most: 20 };
		const lower = (one) => { one.most = 5; };
		const rule = proof(() => { const n = any(int); assume(n >= 1 && n <= 20); assert.ok(n <= settings.most); });
		test("first", async (t) => { await rule(t); });
		test("second", async (t) => { lower(settings); await rule(t); });
	`);
	assert.doesNotMatch(output, /^ok 2/m);
});

await test("doesn't know: `this` from the code around the proof", () => {
	const { output } = runFile(`${HEAD}
		describe("a group", function () {
			this.limit = 3;
			test("arrow", proof(() => { const n = any(int); assume(n >= 1 && n <= 9); assert.ok((this?.limit ?? 10) >= 5); }));
			test("own", proof(() => {
				const n = any(int);
				assume(n >= 1 && n <= 9);
				const box = { n, next() { return [1].map((one) => this.n + one)[0]; } };
				assert.ok(box.next() === n + 1);
			}));
		});
	`);
	assert.match(output, /I don't know: can't read `this` from the code around the proof/);
	assert.match(output, /^ {4}ok 2 - own$/m);
});

await test("errors of assertions are the ones that Node throws", () => {
	const { output } = runFile(`${HEAD}
		const positive = (n) => { assert.ok(n > 0); return n; };
		test("throws", proof(() => {
			const n = any(int);
			assume(n >= -5 && n <= -1);
			assert.throws(() => positive(n), { name: "AssertionError" });
		}));
	`);
	assert.match(output, /I don't know: /);
	assert.doesNotMatch(output, /not true for/);
});

await test("the deepest inputs also fit on the stack of the test", () => {
	const { output } = runFile(`${HEAD}
		const chain = (size) => { let one; for (let i = 0; i < size; i += 1) one = { one }; return one; };
		const fail = (n) => { throw Object.assign(new Error("no"), { detail: chain(n) }); };
		test("nested", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 1300);
			assert.throws(() => fail(n), { detail: chain(n) });
		}));
	`);
	assert.match(output, /I don't know: calls itself more than 1,000 deep/);
});

await test("a proof that logs prints nothing for its inputs", () => {
	const { output } = runFile(`${HEAD}
		const logged = async (n) => { console.log("value", n); await null; console.error("value", n); return n; };
		test("logs", proof(async () => { const n = any(int); assume(n >= 1 && n <= 9); assert.equal(await logged(n), n); }));
		test("after", () => { console.log("still here"); });
	`);
	assert.equal(output.match(/^ok /gm)?.length, 2, output);
	assert.doesNotMatch(output, /value/);
	assert.match(output, /still here/);
});

await test("async code that hangs, or goes on after the proof", () => {
	const { output } = runFile(`${HEAD}
		const settle = async (n) => { for (;;) { await null; if (n !== 5) return n; } };
		test("hangs", proof(async () => { const n = any(int); assume(n >= 1 && n <= 9); assert.equal(await settle(n), n); }));
		test("waits", proof(async () => {
			const n = any(int);
			assume(n >= 1 && n <= 9);
			assert.ok(n > 0);
			if (n === 7) await new Promise(() => {});
		}));
		test("late", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 9);
			assert.ok(n > 0);
			void (async () => { await null; assert.ok(n !== 8); })();
		}));
		test("late error", proof(() => {
			const n = any(int);
			assume(n >= 1 && n <= 9);
			assert.ok(n > 0);
			void Promise.resolve().then(() => { if (n === 3) throw new RangeError("late"); });
		}));
		test("large", proof(async () => { const n = any(int); assert.equal(await settle(n), n); }));
		const half = (n) => { if (n % 2 !== 0) throw new RangeError("odd"); return n / 2; };
		const query = (id) => ({ then(resolve, reject) { if (id === 4) reject(new RangeError("none")); else resolve(id); } });
		test("rejects", proof(() => { const n = any(int); assume(n >= 1 && n <= 9); return assert.rejects(() => half(n), RangeError); }));
		test("no reject", proof(() => { const n = any(int); assume(n >= 2 && n <= 9); return assert.doesNotReject(async () => half(n)); }));
		test("then", proof(() => { const n = any(int); assume(n >= 1 && n <= 9); assert.ok(n > 0); return query(n); }));
	`);
	assert.equal(output.match(/^not ok /gm)?.length, 8, output);
	assert.match(output, /not ok 6 - rejects\n[^]*not true for n = 1: it throws RangeError: odd/);
	assert.match(output, /not ok 7 - no reject\n[^]*not true for n = 3/);
	assert.match(output, /throws RangeError: none for n = 4/);
	assert.match(output, /I don't know: ran out of time on n = 5$/m);
	assert.match(output, /never ends for n = 7: it waits for a promise that nothing settles/);
	assert.match(output, /not true for n = 8/);
	assert.match(output, /throws RangeError: late for n = 3/);
});

await test("a name like `then` changes nothing", () => {
	const { output } = runFile(`${HEAD}
		const RULES = [{ when: 10, then: "large" }, { when: 0, then: "small" }];
		const then = (n) => n + 1;
		const sizeOf = (n) => RULES.find((one) => n >= one.when).then;
		const when = (n) => ({ n, then(next) { return next(this.n); } });
		const spin = (n) => { const one = { then: n }; while (one.then === 1_234_567) {} return one.then; };
		test("data", proof(() => { const n = any(int); assume(n >= 0 && n <= 99); assert.equal(sizeOf(n), n >= 10 ? "large" : "small"); }));
		test("function", proof(() => { const n = any(int); assume(n >= 0 && n < 1e9); assert.ok(then(n) > n); }));
		test("method", proof(() => { const n = any(int); assume(n >= 0 && n <= 99); assert.equal(when(n).then(then), n + 1); }));
		test("returned", proof(() => { const n = any(int); assume(n >= 0 && n <= 99); assert.ok(n >= 0); return { then: n }; }));
		test("builder", proof(() => { const n = any(int); assume(n >= 0 && n <= 99); assert.ok(n >= 0); return when(n); }));
		test("wrong", proof(() => { const n = any(int); assume(n >= 0 && n < 1e9); assert.ok(then(n) !== 1_234_567); }));
		test("spin", proof(() => { const n = any(int); assume(n === 1_234_567); assert.ok(spin(n) > 0); }));
	`);
	assert.equal(output.match(/^ok /gm)?.length, 5, output);
	assert.match(output, /not true for n = 1234566/);
	assert.match(output, /never ends for n = 1234567/);
});
