import { after, getTestContext } from "node:test";
import { getCallSites, styleText } from "node:util";

import { LEFT_OUT, run } from "./run.ts";

type Types = { int: number; number: number; bigint: bigint; boolean: boolean };
export type Type<N extends keyof Types = keyof Types> = { readonly name: N };

export const int: Type<"int"> = { name: "int" };
export const number: Type<"number"> = { name: "number" };
export const bigint: Type<"bigint"> = { name: "bigint" };
export const boolean: Type<"boolean"> = { name: "boolean" };

const inside = (name: string): unknown[] => {
	if (!run.inputs) throw new Error(`\`${name}\` only works inside a proof.`);
	return run.inputs;
};

/**
Stands for every value of a type. List the inputs first, one per line.

@example
const page = any(int);
const isOpen = any(boolean);
*/
export const any: <N extends keyof Types>(type: Type<N>) => Types[N] = () => {
	const value = inside("any")[run.next];
	run.next += 1;
	return value as never;
};

/**
Skips the inputs you don't care about. Put it before the code that uses them. A small range needs both ends.

@example
const n = any(int);
assume(n >= 1 && n <= 300);
*/
export function assume(condition: unknown): asserts condition {
	inside("assume");
	if (condition) return;
	run.outcome ??= LEFT_OUT;
	throw LEFT_OUT;
}

const neverRan = (): Error =>
	new Error("This proof never ran. Pass it to `test` itself: `test(\"…\", proof(() => { … }))`.");

/**
Proves that a rule holds for every input, or fails with an input that breaks it. Pass the result to `test`, or call it yourself.

@example
test(
	"doubling gives an even number",
	proof(() => {
		const n = any(int);
		assume(n >= 0 && n <= 1000);
		assert.ok((n * 2) % 2 === 0);
	}),
);
*/
export const proof = (rule: () => Promise<void> | void): ((...context: unknown[]) => Promise<void>) => {
	type Context = { diagnostic?: (message: string) => void; signal?: AbortSignal };
	if (run.child) return () => Promise.resolve();
	const [, site] = getCallSites(2, { sourceMap: false });
	const started = (async () => {
		const { prepare } = await import("./prove.ts");
		return prepare(site);
	})();
	const results: Promise<void>[] = [];
	let running = 0;
	const around = getTestContext();
	if (around && "plan" in around) {
		after(async () => {
			if (results.length === 0) throw neverRan();
			if (running > 0) await Promise.all(results);
		});
	}

	const start = async (t: Context | undefined): Promise<void> => {
		running += 1;
		try {
			const prove = await started;
			const say = (message: string): void => {
				const note = `${styleText("magenta", "∎")} ${message}`;
				if (typeof t?.diagnostic === "function") t.diagnostic(note);
				else console.log(note);
			};

			await prove(rule, say, t?.signal);
		} finally {
			running -= 1;
		}
	};

	const check = (...context: unknown[]): Promise<void> => {
		const result = start(context[0] ?? getTestContext());
		results.push(result);
		return result;
	};

	return Object.assign(check, {
		then(_: unknown, reject: (error: Error) => void) {
			reject(neverRan());
		},
	});
};
