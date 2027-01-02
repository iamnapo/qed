import { spawn, type ChildProcess } from "node:child_process";
import { clearInterval, setInterval } from "node:timers";
import { fileURLToPath } from "node:url";

import { placeNow } from "./builtins.ts";
import { combinations } from "./inputs.ts";
import { NOTHING } from "./run.ts";
import { queue } from "./settle.ts";

import type { Loaded, Message, Reply, Report, Request } from "./child.ts";
import type { Watch } from "./guard.ts";
import type { Seen } from "./outside.ts";
import type { Source } from "./replay.ts";
import type { ReplayReport, ReplayRequest } from "./trace.ts";

export type Runner = {
	loaded: Promise<Loaded>;
	place: string;
	isLive: () => boolean;
	watch: (pid: number) => () => void;
	look: (look: Source[]) => Promise<Seen[] | undefined>;
	run: (request: Request, limit: number) => Promise<Report | undefined>;
	replay: (replay: ReplayRequest, limit: number) => Promise<ReplayReport | undefined>;
};

const STUCK = 10_000;
const TICKS = 10;
const runners = new Map<string, Runner>();
const live = new Set<ChildProcess>();
process.once("exit", () => {
	for (const one of live) one.kill("SIGKILL");
});

export const countdown = (limit: number, stop: () => void): NodeJS.Timeout => {
	const tick = limit / TICKS;
	let left = TICKS;
	let last = performance.now();
	const timer = setInterval(() => {
		const now = performance.now();
		const wasBlocked = now - last > tick * 2;
		last = now;
		if (wasBlocked) return;
		left -= 1;
		if (left > 0) return;
		clearInterval(timer);
		stop();
	}, tick);
	return timer;
};

export const track = (child: ChildProcess): void => {
	live.add(child);
	child.once("exit", () => {
		live.delete(child);
	});
	child.unref();
};

const options = (): string[] => {
	const kept: string[] = [];
	const args = process.execArgv;
	for (let index = 0; index < args.length; index += 1) {
		const arg = args[index] ?? "";
		const takesValue = [
			"--import",
			"--require",
			"-r",
			"--loader",
			"--experimental-loader",
			"--conditions",
			"-C",
			"--env-file",
			"--env-file-if-exists",
			"--config-file",
			"--experimental-config-file",
		].includes(arg);
		if (takesValue) kept.push(arg, args[index + 1] ?? "");
		if (takesValue) index += 1;
		else if (
			/^--(?:import|require|loader|experimental-loader|conditions|config-file|env-file|no-|preserve-symlinks|experimental-(?!test))/.test(
				arg,
			)
		)
			kept.push(arg);
	}

	return kept;
};

const start = (url: string, replaced: Record<string, string>): Runner => {
	const { NODE_TEST_CONTEXT: _context, NODE_V8_COVERAGE: _coverage, ...env } = process.env;
	const child = spawn(
		process.execPath,
		[...options(), "--no-warnings", fileURLToPath(new URL("child.js", import.meta.url))],
		{ env: { ...env, QED_CHILD: "1" }, serialization: "advanced", stdio: ["ignore", "ignore", "ignore", "ipc"] },
	);
	track(child);
	type Waiting = { resolve: (reply: Reply | undefined) => void; timer: NodeJS.Timeout; at: number | undefined };
	const waiting = new Map<number, Waiting>();
	const settle = (): void => {
		for (const [id, { at, resolve }] of waiting) resolve(at === undefined ? undefined : { id, at });
		waiting.clear();
	};

	const stop = (): void => {
		child.kill("SIGKILL");
	};

	child.on("error", settle);
	child.once("exit", settle);
	child.on("message", (reply: Reply) => {
		const asked = waiting.get(reply.id);
		if (!asked) return;
		if (reply.at !== undefined) {
			asked.at = reply.at;
			clearInterval(asked.timer);
			asked.timer = countdown(STUCK, stop);
			return;
		}

		asked.resolve(reply);
		waiting.delete(reply.id);
	});
	child.channel?.unref();

	const isLive = (): boolean => child.connected && live.has(child);
	const inOrder = queue();
	let next = 0;
	const ask = (
		message:
			| { load: string; replaced: Record<string, string> }
			| { look: Source[] }
			| { request: Request }
			| { replay: ReplayRequest },
		limit: number,
	): Promise<Reply | undefined> =>
		inOrder(async () => {
			if (!isLive()) return;
			const id = next;
			next += 1;
			const { promise, resolve } = Promise.withResolvers<Reply | undefined>();
			const asked: Waiting = { resolve, timer: countdown(limit, stop), at: undefined };
			waiting.set(id, asked);
			child.send({ id, ...message } satisfies Message);
			try {
				return await promise;
			} finally {
				clearInterval(asked.timer);
			}
		});

	const loaded = (async (): Promise<Loaded> => {
		const reply = await ask({ load: url, replaced }, 60_000);
		if (reply?.loaded) return reply.loaded;
		throw new Error(reply?.error ?? "it stopped, or took more than a minute");
	})();
	void Promise.allSettled([loaded]);
	const tell = (message: Watch): void => {
		if (child.connected) child.send(message);
	};

	return {
		loaded,
		place: placeNow(),
		isLive,
		watch(pid) {
			tell({ watch: pid });
			return () => {
				tell({ forget: pid });
			};
		},
		async look(look) {
			const reply = await ask({ look }, 60_000);
			if (reply?.error) throw new Error(reply.error);
			return reply?.seen;
		},
		async run(request, limit) {
			const reply = await ask({ request }, limit);
			if (reply?.error) throw new Error(reply.error);
			return reply?.at === undefined
				? reply?.report
				:	{ ...NOTHING, slow: [combinations(request).rowAt(reply.at)], kept: [] };
		},
		async replay(replay, limit) {
			const reply = await ask({ replay }, limit);
			if (reply?.error) throw new Error(reply.error);
			return reply?.replayed;
		},
	};
};

export const runnerFor = (url: string, replaced: Record<string, string> = {}): Runner => {
	const key = JSON.stringify([url, replaced]);
	const known = runners.get(key);
	const runner = known?.isLive() ? known : start(url, replaced);
	runners.set(key, runner);
	return runner;
};
