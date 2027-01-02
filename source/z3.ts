import { spawn, type ChildProcess } from "node:child_process";
import { clearInterval } from "node:timers";

import { countdown, track } from "./runner.ts";

export type Answer = { answer: "sat" | "unknown" | "unsat"; values: string[]; reason: string };

export const STEPS = 30_000_000;
const SECONDS = 120;
const MEGABYTES = 4096;
const OLDEST = 20_000;

export const split = (text: string): string[] => {
	const parts: string[] = [];
	let depth = 0;
	let part = "";
	for (const character of text) {
		if (/\s/.test(character) && depth === 0) {
			if (part) parts.push(part);
			part = "";
			continue;
		}

		if (character === "(") depth += 1;
		else if (character === ")") depth -= 1;
		part += character;
	}

	if (part) parts.push(part);
	return parts;
};

export class Missing extends Error {}

export class Solver {
	readonly #process: ChildProcess;

	readonly #ready: Promise<void>;

	#declared: string[] = [];

	#output = "";

	#marker = 0;

	#spent = 0;

	#waiting: { marker: string; resolve: (text: string | undefined) => void } | undefined;

	#failed: string | undefined;

	left = STEPS;

	readonly started = Date.now();

	constructor() {
		this.#process = spawn("z3", ["-in", "-smt2", `-memory:${MEGABYTES}`], {
			stdio: ["pipe", "pipe", "ignore"],
		});
		track(this.#process);
		const end = (reason: string) => (): void => {
			this.#failed ??= reason;
			this.#waiting?.resolve(undefined);
			this.#waiting = undefined;
		};

		this.#process.once("error", end("missing"));
		this.#process.once("close", end("it ran out of memory"));
		this.#process.stdin?.on("error", end("it stopped"));
		this.#process.stdout?.setEncoding("utf8").on("data", (text: string) => {
			this.#read(text);
		});
		for (const stream of [this.#process.stdin, this.#process.stdout])
			(stream as unknown as { unref: () => void } | null)?.unref();
		this.#ready = this.#check();
		void Promise.allSettled([this.#ready]);
	}

	async #check(): Promise<void> {
		const answer = await this.#ask("");
		if (answer === undefined)
			throw new Missing(
				`qed needs Z3, and it ${this.#failed === "missing" ? "isn't installed" : "doesn't start"}. Try \`brew install z3\`.`,
			);
		this.#send("(declare-const warm-up Int)");
	}

	#send(text: string): void {
		if (this.#failed === undefined) this.#process.stdin?.write(`${text}\n`);
	}

	async #ask(text: string): Promise<string | undefined> {
		if (this.#failed !== undefined) return undefined;
		this.#marker += 1;
		const marker = `qed-${this.#marker}`;
		const { promise, resolve } = Promise.withResolvers<string | undefined>();
		this.#waiting = { marker, resolve };
		const timer = countdown(SECONDS * 1000, () => {
			this.stop();
		});
		this.#send(`${text}\n(echo "${marker}")`);
		const answer = await promise;
		clearInterval(timer);
		return answer;
	}

	#read(text: string): void {
		this.#output += text;
		if (!this.#waiting) return;
		const end = this.#output.indexOf(`${this.#waiting.marker}\n`);
		if (end === -1) return;
		const { marker, resolve } = this.#waiting;
		const answer = this.#output.slice(0, end);
		this.#output = this.#output.slice(end + marker.length + 1);
		this.#waiting = undefined;
		resolve(answer);
	}

	get pid(): number {
		return this.#process.pid ?? 0;
	}

	get alive(): boolean {
		return this.#failed === undefined;
	}

	async ready(): Promise<void> {
		await this.#ready;
	}

	declare(text: string): void {
		this.#declared.push(text);
		this.#send(text);
	}

	reset(): void {
		if (this.#declared.length === 0) return;
		this.#declared = [];
		this.#send("(reset)");
	}

	async solve(
		facts: readonly string[],
		{
			steps = this.left,
			values = [],
			fresh = false,
		}: { steps?: number | undefined; values?: string[]; fresh?: boolean } = {},
	): Promise<Answer> {
		if (this.#failed !== undefined) return { answer: "unknown", values: [], reason: this.#failed };
		const limit = Math.min(steps, this.left);
		if (limit <= 0) return { answer: "unknown", values: [], reason: "it ran out of steps" };
		const open = fresh ? ["(reset)", ...this.#declared] : ["(push)"];
		const text = await this.#ask(
			[
				...open,
				`(set-option :rlimit ${limit})`,
				...facts.map((fact) => `(assert ${fact})`),
				"(check-sat)",
				"(get-info :rlimit)",
			].join("\n"),
		);
		const answer = /^(sat|unknown|unsat)$/m.exec(text ?? "")?.[1] as Answer["answer"] | undefined;
		const spent = Number(/\(:rlimit (\d+)\)/.exec(text ?? "")?.[1] ?? this.#spent);
		this.left -= Math.max(0, spent - this.#spent);
		this.#spent = spent;
		const isBroken = text?.includes("(error") ?? true;
		if (isBroken) this.#failed ??= `it said: ${text?.trim()}`;
		if (!answer || isBroken) return { answer: "unknown", values: [], reason: this.#failed ?? "it gave no answer" };
		let found: string[] = [];
		if (answer === "sat" && values.length > 0) {
			const model = await this.#ask(`(get-value (${values.join(" ")}))`);
			if (model === undefined || model.includes("(error")) {
				this.#failed ??= "it gave no values";
				return { answer: "unknown", values: [], reason: this.#failed };
			}

			found = split(model.trim().slice(1, -1)).map((pair) => split(pair.slice(1, -1)).at(-1) ?? "");
		}

		this.#send(fresh ? `(reset)\n${this.#declared.join("\n")}` : "(pop)");
		return { answer, values: found, reason: answer === "unknown" ? "it gave up" : "" };
	}

	stop(): void {
		this.#failed ??= "it stopped";
		this.#process.kill("SIGKILL");
		this.#waiting?.resolve(undefined);
		this.#waiting = undefined;
	}
}

let spare: Solver | undefined;

export const warm = (): void => {
	if (spare?.alive && Date.now() - spare.started < OLDEST) return;
	spare?.stop();
	spare = new Solver();
};

export const open = async (): Promise<Solver> => {
	warm();
	const solver = spare!;
	spare = undefined;
	await solver.ready();
	warm();
	return solver;
};
