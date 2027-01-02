import { isPromise } from "node:util/types";

import { HIDDEN } from "./builtins.ts";
import { combinations, type Rows } from "./inputs.ts";
import { isAlike, levelsOf } from "./outside.ts";
import { LEFT_OUT } from "./run.ts";
import { drive, timed, type Thrown } from "./settle.ts";

import type { Copy } from "./replay.ts";

export type Trace = {
	outcome: "assert" | "done" | "endless" | "left out" | "stopped" | "throw";
	at: number;
	locals: [name: string, value: unknown][];
};
export type CallRecord = { args: unknown[]; result: unknown; finished: boolean; parent: number | undefined };
export type ReplayRequest = Copy & Rows & { certain: boolean; recursive: boolean; steps: number };
export type ReplayReport = {
	finished: boolean;
	constants: unknown[];
	runs: Trace[];
	loops: Map<string, unknown[][][]>;
	calls: Map<string, CallRecord[]>;
	deep: unknown[] | undefined;
	odd: number | undefined;
	recursed: boolean;
	strayed: unknown[] | undefined;
	strange: number | undefined;
};

export const DEEPEST = 1000;
const MOST_ROWS = 40;
const MOST_CALLS = 400;

class Stop extends Error {
	readonly outcome: Trace["outcome"];
	constructor(outcome: Trace["outcome"]) {
		super();
		this.outcome = outcome;
	}
}

type Loop = { id: number; rows: unknown[][]; keep: boolean; saved: unknown[]; count: number; next: number };
type Frame = { id: number | undefined; key: string; record: number | undefined };
type Named = { qed?: number; toString: () => string };

export const describe = (error: unknown): string => {
	try {
		return error instanceof Error ? `${error.name}: ${error.message}` : String(error);
	} catch {
		return "something that can't be shown";
	}
};

const plain = (value: unknown): unknown =>
	typeof value === "function" || (typeof value === "object" && value !== null) ? undefined : value;

const shown = (value: unknown): unknown =>
	Array.isArray(value) && value.every((item) => Object.is(plain(item), item))
		? [...(value as unknown[])]
		: plain(value);

const isSame = (work: () => unknown, value: unknown): boolean => {
	try {
		return isAlike(work(), value);
	} catch {
		return false;
	}
};

export class Recorder {
	readonly #request: ReplayRequest;

	#inputs: unknown[] = [];

	#steps = Number.POSITIVE_INFINITY;

	#checked = false;

	#locals: [string, unknown][] = [];

	#stack: Frame[] = [];

	#outcome: unknown;

	#entered: { id: number; at: number }[] = [];

	#thrown: { error: unknown; at: number } | undefined;

	readonly #active = new Map<number, number>();

	at = 0;

	deep: unknown[] | undefined;

	odd: number | undefined;

	recursed = false;

	readonly loops: ReplayReport["loops"] = new Map();

	readonly calls: ReplayReport["calls"] = new Map();

	readonly constants: readonly unknown[];

	readonly outside: unknown[] = [];

	constructor(request: ReplayRequest, constants: readonly unknown[]) {
		this.#request = request;
		this.constants = constants;
	}

	step(): void {
		this.#steps -= 1;
		if (this.#steps < 0) throw new Stop("stopped");
	}

	begin(inputs: unknown[]): void {
		this.#inputs = inputs;
		this.#steps = this.#request.steps;
		this.#checked = false;
		this.#locals = [];
		this.#stack = [{ id: undefined, key: "", record: undefined }];
		this.#outcome = undefined;
		this.#entered = [];
		this.#active.clear();
	}

	end(thrown: Thrown): Trace {
		const trace = (outcome: Trace["outcome"]): Trace => ({
			outcome,
			at: this.at,
			locals: this.#locals.map(([name, value]) => [name, shown(value)]),
		});
		if (thrown && this.#thrown && this.#thrown.error === thrown.error) this.at = this.#thrown.at;
		if (this.#outcome === LEFT_OUT) return trace("left out");
		if (this.#outcome instanceof Stop) return trace("assert");
		if (!thrown) return trace("done");
		const { error } = thrown;
		return trace(error instanceof Stop ? error.outcome : "throw");
	}

	prepare(works: (() => unknown)[]): void {
		for (const [index, work] of works.entries())
			Object.defineProperty(this.outside, index, {
				configurable: true,
				get: () => {
					const value = work();
					Object.defineProperty(this.outside, index, { value });
					return value;
				},
			});
	}

	key(id: number, value: unknown): unknown {
		if (typeof value === "function" || (typeof value === "object" && value !== null) || HIDDEN.has(value as string))
			this.odd ??= id;
		return value;
	}

	enter(id: number): void {
		const active = this.#active.get(id) ?? 0;
		if (active > 0) this.recursed = true;
		this.#active.set(id, active + 1);
		this.#entered.push({ id, at: this.at });
		if (this.#entered.length > DEEPEST + 1) this.deep ??= this.#inputs;
	}

	leave(): void {
		const { id, at } = this.#entered.pop() ?? { id: 0, at: 0 };
		this.#active.set(id, (this.#active.get(id) ?? 1) - 1);
		this.at = at;
	}

	throws(error: unknown): unknown {
		if (Object(error) !== error) this.#thrown = { error, at: this.at };
		return error;
	}

	threw(error: unknown): void {
		if (this.#thrown?.error !== error) this.#thrown = { error, at: this.at };
	}

	inner(id: number, work: () => unknown): unknown {
		this.enter(id);
		this.at = id;
		try {
			return work();
		} catch (error) {
			this.threw(error);
			throw error;
		} finally {
			this.leave();
		}
	}

	async later(id: number, work: () => Promise<unknown>): Promise<unknown> {
		this.enter(id);
		this.at = id;
		try {
			return await work();
		} catch (error) {
			this.threw(error);
			throw error;
		} finally {
			this.leave();
		}
	}

	judge(id: number, url: string, path: readonly string[]): (...args: unknown[]) => unknown {
		let found: unknown = process.getBuiltinModule(url as "node:assert");
		for (const name of path) found = Reflect.get(found as object, name);
		const check = found as (...args: unknown[]) => unknown;
		const failed = (error: unknown): unknown => {
			if (error === LEFT_OUT || error instanceof Stop) return error;
			this.at = id;
			this.#checked = true;
			this.#outcome ??= new Stop("assert");
			return this.#outcome;
		};

		const later = async (result: Promise<unknown>): Promise<void> => {
			try {
				await result;
			} catch (error) {
				throw failed(error);
			}
		};

		return (...args) => {
			if (this.#entered.length + (levelsOf(args, DEEPEST) - 2) * 2 > DEEPEST) this.deep ??= this.#inputs;
			try {
				const result = check(...args);
				this.#checked = true;
				return isPromise(result) ? later(result) : result;
			} catch (error) {
				throw failed(error);
			}
		};
	}

	name(id: number, code: Named, text: string): Named {
		code.qed = id;
		code.toString = () => {
			this.odd ??= id;
			return text;
		};

		return code;
	}

	peek(read: () => unknown): unknown {
		try {
			return read();
		} catch {
			return undefined;
		}
	}

	input(index: number): unknown {
		return this.#inputs[index];
	}

	see(name: string, value: unknown): void {
		this.#locals.push([name, value]);
	}

	caught(error: unknown): void {
		if (error instanceof Stop) throw error;
		if (error === LEFT_OUT) throw LEFT_OUT;
	}

	assume(condition: unknown): void {
		if (condition) return;
		this.#outcome ??= LEFT_OUT;
		throw LEFT_OUT;
	}

	assert(id: number, condition: unknown): void {
		this.#checked = true;
		if (condition) return;
		this.at = id;
		this.#outcome ??= new Stop("assert");
		throw this.#outcome;
	}

	loop(id: number): Loop {
		const key = `${this.#stack.at(-1)?.key ?? ""}|${id}`;
		const runs = this.loops.get(key) ?? [];
		this.loops.set(key, runs);
		const rows: unknown[][] = [];
		const keep = !this.#request.lists && runs.length < MOST_ROWS * 4;
		if (keep) runs.push(rows);
		return { id, rows, keep, saved: [], count: 0, next: 1 };
	}

	head(loop: Loop, values: unknown[]): void {
		this.at = loop.id;
		this.step();
		if (loop.keep) {
			const row = [...values.map((value) => plain(value)), this.#checked];
			if (loop.rows.length < MOST_ROWS) loop.rows.push(row);
			else loop.rows[MOST_ROWS] = row;
		}

		if (this.#request.certain && loop.count > 0 && values.every((value, index) => Object.is(value, loop.saved[index])))
			throw new Stop("endless");
		loop.count += 1;
		if (loop.count !== loop.next) {
			return;
		}

		loop.saved = values;
		loop.next *= 2;
	}

	call(site: number, code: Named & ((...values: unknown[]) => unknown), ...args: unknown[]): unknown {
		this.step();
		const outer = this.#stack.at(-1);
		const again = this.#stack.find(({ id }) => id !== undefined && id === code.qed);
		if (again) this.recursed = true;
		const key = again?.key ?? `${outer?.key ?? ""}>${site}`;
		const at = this.at;
		let record: CallRecord | undefined;
		let index: number | undefined;
		if (this.#request.recursive && !this.#request.lists) {
			const records = this.calls.get(key) ?? [];
			this.calls.set(key, records);
			if (records.length < MOST_CALLS) {
				record = {
					args: args.map((value) => plain(value)),
					result: undefined,
					finished: false,
					parent: again && this.#stack.findLast(({ id }) => id === code.qed)?.record,
				};
				index = records.length;
				records.push(record);
			}
		}

		this.#stack.push({ id: code.qed, key, record: index });
		if (this.#stack.length > DEEPEST + 1) this.deep ??= this.#inputs;
		let result: unknown;
		try {
			result = code(...args);
		} finally {
			this.#stack.pop();
		}

		this.at = at;
		if (record) {
			record.result = plain(result);
			record.finished = true;
		}

		return result;
	}
}

export const replay = async (request: ReplayRequest, constants: unknown[]): Promise<ReplayReport> => {
	const { total, rowAt } = combinations(request);
	const patience = request.lists ? 60_000 : 5000;
	const recorder = new Recorder(request, constants);
	const run = (code: string): unknown => ((0, eval)(code) as ($: Recorder) => unknown)(recorder);
	const copies = run(request.outside) as (() => unknown)[];
	const report: ReplayReport = {
		finished: false,
		constants,
		runs: [],
		loops: recorder.loops,
		calls: recorder.calls,
		deep: undefined,
		odd: undefined,
		recursed: false,
		strayed: undefined,
		strange: undefined,
	};
	const check = (): void => {
		const index = copies.findIndex((work, at) => !isSame(work, constants[at]));
		if (index !== -1) report.strange = index;
	};

	if (total === 0 && !timed(check, patience)) return report;
	report.finished = await drive({
		rule: run(request.rule) as () => unknown,
		waits: request.waits,
		total,
		patience,
		before(index) {
			recorder.begin(rowAt(index));
		},
		after(index, thrown) {
			const trace = recorder.end(thrown);
			if (!request.lists) report.runs.push(trace);
			if (request.lists && trace.outcome !== "done" && trace.outcome !== "left out") report.strayed = rowAt(index);
			report.deep = recorder.deep;
			return Boolean(report.deep ?? report.strayed) || recorder.odd !== undefined;
		},
	});
	report.odd = recorder.odd;
	report.recursed = recorder.recursed;
	return report;
};
