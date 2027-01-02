import { AsyncLocalStorage } from "node:async_hooks";
import vm from "node:vm";

import { combinations, type Rows } from "./inputs.ts";
import { LEFT_OUT, run } from "./run.ts";

export type Thrown = { error: unknown } | undefined;
type Drive = {
	rule: () => unknown;
	waits: boolean;
	total: number;
	patience: number;
	before: (index: number) => void;
	after: (index: number, thrown: Thrown) => boolean;
	slow?: (index: number) => boolean;
	waiting?: (index: number) => void;
};

const LOOP = Symbol.for("@iamnapo/qed loop");
const script = new vm.Script("globalThis[Symbol.for(\"@iamnapo/qed loop\")]()");
const later = setImmediate;
const late: unknown[] = [];
const quiet = new AsyncLocalStorage<boolean>();

export class Pending extends Error {}

export const timed = (loop: () => void, timeout: number): boolean => {
	Object.defineProperty(globalThis, LOOP, { value: loop, configurable: true });
	try {
		script.runInThisContext({ timeout });
		return true;
	} catch (error) {
		if ((error as NodeJS.ErrnoException).code !== "ERR_SCRIPT_EXECUTION_TIMEOUT") throw error;
		return false;
	}
};

const turn = (): Promise<void> =>
	new Promise((resolve) => {
		later(resolve);
	});

const stillPending = async (): Promise<never> => {
	await turn();
	throw new Pending();
};

export const keepLate = (error: unknown): void => {
	late.push(error);
};

const settle = async (rule: () => unknown): Promise<Thrown> => {
	let thrown: Thrown;
	late.length = 0;
	try {
		await Promise.race([rule(), stillPending()]);
	} catch (error) {
		thrown = { error };
	}

	await turn();
	return thrown ?? (late.length > 0 ? { error: late[0] } : undefined);
};

const isThenable = (value: unknown): boolean =>
	Object(value) === value && typeof (value as { then?: unknown }).then === "function";

export const drive = async ({
	rule,
	waits,
	total,
	patience,
	before,
	after,
	slow,
	waiting,
}: Drive): Promise<boolean> => {
	let index = 0;
	let isDone = false;
	const end = (thrown: Thrown): void => {
		isDone = after(index, thrown);
		index += 1;
	};

	let promised: unknown;
	const loop = (): void => {
		while (index < total && !isDone) {
			before(index);
			let thrown: Thrown;
			try {
				const result = rule();
				if (isThenable(result)) {
					promised = result;
					return;
				}
			} catch (error) {
				thrown = { error };
			}

			end(thrown);
		}
	};

	while (index < total && !isDone) {
		if (waits || promised) {
			const result = promised;
			promised = undefined;
			waiting?.(index);
			if (!result) before(index);
			end(await settle(result ? () => result : rule));
			continue;
		}

		const first = index;
		if (timed(loop, patience) || (slow && index > first)) continue;
		if (!slow?.(index)) return false;
		index += 1;
	}

	return true;
};

const filtered = (stream: NodeJS.WriteStream): NodeJS.WriteStream =>
	new Proxy(stream, {
		get(target, key) {
			const value: unknown = Reflect.get(target, key);
			if (typeof value !== "function") return value;
			return (...args: unknown[]): unknown =>
				key === "write" && quiet.getStore() ? true : Reflect.apply(value, target, args);
		},
	});

const mute = (): (() => void) => {
	const streams = console as unknown as Record<"_stderr" | "_stdout", NodeJS.WriteStream>;
	const { _stderr, _stdout } = streams;
	Object.assign(streams, { _stderr: filtered(_stderr), _stdout: filtered(_stdout) });
	return () => {
		Object.assign(streams, { _stderr, _stdout });
	};
};

export const queue = (): (<T>(work: () => Promise<T>) => Promise<T>) => {
	let last: Promise<unknown> = Promise.resolve();
	return (work) => {
		const before = last;
		const result = (async () => {
			await before;
			return work();
		})();
		last = Promise.allSettled([result]);
		return result;
	};
};

export const inTurn = queue();

export const failsHere = (
	rule: () => unknown,
	rows: Rows,
	{ waits, logs, patience }: { waits: boolean; logs: boolean; patience: number },
): Promise<unknown[] | undefined> =>
	inTurn(async () => {
		const { total, rowAt } = combinations(rows);
		let failed: unknown[] | undefined;
		const restore = logs ? mute() : undefined;
		const others = process.rawListeners("unhandledRejection");
		const listen = (error: unknown, promise: Promise<unknown>): void => {
			if (quiet.getStore()) keepLate(error);
			else for (const other of others) Reflect.apply(other, process, [error, promise]);
		};

		process.removeAllListeners("unhandledRejection");
		process.on("unhandledRejection", listen);
		try {
			const isFinished = await quiet.run(true, () =>
				drive({
					rule,
					waits,
					total,
					patience,
					before(index) {
						run.inputs = rowAt(total - 1 - index);
						run.next = 0;
						run.outcome = undefined;
					},
					after(_index, thrown) {
						if (thrown && run.outcome !== LEFT_OUT) failed = run.inputs;
						return failed !== undefined;
					},
					slow: () => false,
				}));
			return isFinished ? failed : run.inputs;
		} finally {
			process.off("unhandledRejection", listen);
			for (const other of others) process.on("unhandledRejection", other as typeof listen);
			restore?.();
			run.inputs = undefined;
		}
	});
