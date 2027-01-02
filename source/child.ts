import { AssertionError } from "node:assert";
import { registerHooks, stripTypeScriptTypes } from "node:module";
import { getCallSites, inspect } from "node:util";
import { isPromise } from "node:util/types";
import { Worker } from "node:worker_threads";

import { changed, textOf } from "./builtins.ts";
import { combinations, type Rows } from "./inputs.ts";
import { neededIn } from "./needed.ts";
import { isPlain, isReadable, partsOf, watch, type Seen } from "./outside.ts";
import { guess } from "./resolve.ts";
import { LEFT_OUT, NOTHING, run } from "./run.ts";
import { drive, inTurn, keepLate, Pending } from "./settle.ts";
import { describe, replay, type ReplayReport, type ReplayRequest } from "./trace.ts";

import type { Watch } from "./guard.ts";
import type { Source } from "./replay.ts";

export type Place = { url: string; line: number; column: number };
export type Loaded = {
	entry: string;
	isPartial: boolean;
	files: Record<string, string>;
	links: Record<string, string>;
	changed: string | undefined;
};
export type Request = Rows & {
	rule: { url: string; code: string; text: string };
	functions: { url: string; name: string; text: string; isClass: boolean }[];
	outside: Source[] | undefined;
	assertions: number;
	waits: boolean;
	patience: number;
	tries: number;
};
export type Failure = { inputs: unknown[]; message: string; place: Place | undefined; assertion: boolean };
export type Report = {
	different: string | undefined;
	altered: string | undefined;
	failure: Failure | undefined;
	hidden: Failure | undefined;
	slow: unknown[][];
	pending: unknown[] | undefined;
	reached: Place[];
	unchecked: unknown[] | undefined;
	kept: unknown[][];
};
export type Message
	= | { id: number; load: string; replaced: Record<string, string> }
		| { id: number; look: Source[] }
		| { id: number; request: Request }
		| { id: number; replay: ReplayRequest };
export type Reply = {
	id: number;
	loaded?: Loaded;
	seen?: Seen[];
	report?: Report;
	replayed?: ReplayReport;
	error?: string;
	at?: number;
};

class Failed extends Error {
	readonly place: Place | undefined;
	constructor(message: string, place: Place | undefined) {
		super(message);
		this.place = place;
	}
}

const HERE = new URL(".", import.meta.url).href;
const STUB = "qed:";
const MOST_BITS = 20_000;
let entry = "";
let isPartial = false;
const files: Loaded["files"] = {};
const links: Loaded["links"] = {};
const scopes = new Map<string, (code: string) => unknown>();

export const register = (url: string, scope: (code: string) => unknown): void => {
	scopes.set(url, scope);
};

let missing = 0;
let checked = false;
let inputs: unknown[] = [];
let reached = new Map<string, Place>();

let replaced: Record<string, string> = {};

const userPlace = (): Place | undefined => {
	const site = getCallSites(4, { sourceMap: false })[3];
	return site && { url: site.scriptName || entry, line: site.lineNumber, column: site.columnNumber - 1 };
};

const SIDES = new Set(["==", "deepEqual", "deepStrictEqual", "partialDeepStrictEqual", "strictEqual"]);

const print = (value: unknown): string => inspect(value, { breakLength: Number.POSITIVE_INFINITY, depth: 4 });

const messageOf = ({ actual, expected, generatedMessage, message, operator }: AssertionError): string => {
	const values = SIDES.has(operator) ? `it's ${print(actual)}, not ${print(expected)}` : "";
	if (generatedMessage) return values || (message.split("\n", 1)[0] ?? "");
	if (!values) return message;
	const diff = new AssertionError({ actual, expected, message: " ", operator }).message.slice(1);
	return `${message.endsWith(diff) ? message.slice(0, message.length - diff.length) : message} (${values})`;
};

type Check = (...args: unknown[]) => unknown;

const failed = (message: string, place: Place | undefined): Error => {
	const error = new Failed(message, place);
	run.outcome ??= error;
	return error;
};

const failedBy = (error: unknown, place: Place | undefined, given: unknown): unknown => {
	if (error === LEFT_OUT || error instanceof Failed) return error;
	if (error instanceof AssertionError) return failed(messageOf(error), place);
	return failed(error instanceof Error && error === given ? error.message : `it throws ${describe(error)}`, place);
};

const judgeLater = async (result: Promise<unknown>, place: Place | undefined, given: unknown): Promise<void> => {
	try {
		await result;
	} catch (error) {
		throw failedBy(error, place, given);
	}
};

const judge = (real: Check | undefined, args: unknown[]): unknown => {
	checked = true;
	if (missing > 0) {
		const place = userPlace();
		const key = JSON.stringify(place);
		if (place && !reached.has(key)) {
			reached.set(key, place);
			missing -= 1;
		}
	}

	if (!real) {
		if (args[0]) return undefined;
		const said = args[1] instanceof Error ? args[1].message : args[1];
		throw failed(typeof said === "string" ? said : "", userPlace());
	}

	try {
		const result = real(...args);
		return isPromise(result) ? judgeLater(result, userPlace(), args.at(-1)) : result;
	} catch (error) {
		throw failedBy(error, userPlace(), args.at(-1));
	}
};

const ok = (...args: unknown[]): void => {
	judge(undefined, args);
};

export const wrapAssert = (real: object): object => {
	const checks = Object.fromEntries(
		Object.entries(real)
			.filter(([name, value]) => typeof value === "function" && /^[a-z]/.test(name) && name !== "strict")
			.map(([name, value]) => [name, (...args: unknown[]) => judge(value as Check, args)]),
	);
	return Object.assign(ok.bind(undefined), real, checks, { ok });
};

const assertModule = (name: string): string => {
	const names = Object.keys(process.getBuiltinModule(name as "node:assert")).filter((key) => key !== "default");
	return `
		import { wrapAssert } from ${JSON.stringify(import.meta.url)};
		const fake = wrapAssert(process.getBuiltinModule(${JSON.stringify(name)}));
		fake.strict = wrapAssert(process.getBuiltinModule("node:assert/strict"));
		export default fake;
		${names.map((key) => `const $${key} = fake.${key}; export { $${key} as ${key} };`).join("\n")}
	`;
};

registerHooks({
	resolve(specifier, info, next) {
		const from = info.parentURL ?? "";
		const name = ["assert", "assert/strict"].includes(specifier) ? `node:${specifier}` : specifier;
		if (
			(name === "node:assert" || name === "node:assert/strict")
			&& !from.startsWith(HERE)
			&& !info.conditions.includes("require")
		) {
			links[`${from} ${specifier}`] = name;
			return { url: STUB + name, format: "module", shortCircuit: true };
		}

		let result: ReturnType<typeof next>;
		try {
			result = next(specifier, info);
		} catch (error) {
			const url = guess(specifier, from);
			if (!url) throw error;
			result = next(url, info);
		}

		if (!from.startsWith(HERE) && !info.conditions.includes("require")) links[`${from} ${specifier}`] = result.url;
		return result;
	},
	load(url, info, next) {
		if (url.startsWith(STUB))
			return { format: "module", source: assertModule(url.slice(STUB.length)), shortCircuit: true };
		const source = replaced[url];
		const result = source === undefined ? next(url, info) : { format: "module", source, shortCircuit: true };
		if (
			(result.format !== "module" && result.format !== "module-typescript")
			|| url.startsWith(HERE)
			|| !result.source
		) {
			if (url === entry) throw new Error("it isn't an ES module");
			return result;
		}

		const text = typeof result.source === "string" ? result.source : new TextDecoder().decode(result.source);
		files[url] = result.format === "module-typescript" ? stripTypeScriptTypes(text) : text;
		const name = `$qed${Math.random().toString(36).slice(2)}`;
		const needed = url === entry ? neededIn(files[url]) : undefined;
		if (needed) ({ isPartial } = needed);
		return {
			...result,
			format: needed ? "module" : result.format,
			source: `${needed?.code ?? text}\nimport { register as ${name} } from ${JSON.stringify(import.meta.url)};\n${name}(${JSON.stringify(url)}, function () { return eval(arguments[0]); });`,
		};
	},
});

const valueOf = async ({ url, name }: { url: string; name: string }): Promise<unknown> =>
	name ? scopes.get(url)?.(name) : ((await import(url)) as { default: unknown }).default;

const shown = (value: unknown, { texts }: Source): unknown => {
	if (typeof value === "bigint" && BigInt.asIntN(MOST_BITS, value) !== value) return {};
	if (typeof value !== "function" && (typeof value !== "object" || value === null)) return value;
	const isData = isReadable(value, texts);
	return { isData, ...(isData && isPlain(value) && { value }) };
};

const sameText = async ({ rule, functions }: Request): Promise<string | undefined> => {
	for (const { url, name, text } of functions) {
		const value = await valueOf({ url, name });
		if (typeof value !== "function" || textOf(value) !== text) return text;
	}

	const value = scopes.get(rule.url)?.(rule.code);
	return typeof value === "function" && textOf(value) === rule.text ? undefined : rule.text;
};

const execute = async (
	request: Request,
	rule: () => unknown,
	roots: { name: string; value: unknown }[],
	tell: (index: number) => void,
): Promise<Report> => {
	const { patience, tries, waits } = request;
	const { total, rowAt } = combinations(request);
	const report: Report = { ...NOTHING, slow: [], kept: [] };
	const alteration = watch(roots);
	missing = request.assertions;
	reached = new Map();
	await drive({
		rule,
		waits,
		total,
		patience,
		waiting: tell,
		before(index) {
			inputs = rowAt(index);
			checked = false;
			run.inputs = inputs;
			run.next = 0;
			run.outcome = undefined;
		},
		after(_index, thrown) {
			const { outcome } = run as { outcome: unknown };
			const error = thrown?.error;
			report.altered = alteration(outcome !== LEFT_OUT && Boolean(thrown ?? outcome));
			if (!report.altered && outcome === LEFT_OUT) return false;
			if (error instanceof Pending) report.pending = inputs;
			else if (outcome instanceof Failed && error !== outcome)
				report.hidden = { inputs, message: outcome.message, place: outcome.place, assertion: true };
			else if (error instanceof Failed)
				report.failure = { inputs, message: error.message, place: error.place, assertion: true };
			else if (thrown) report.failure = { inputs, message: describe(error), place: undefined, assertion: false };
			if (report.altered ?? report.pending ?? report.hidden ?? report.failure) return true;
			if (report.kept.length < 200) report.kept.push(inputs);
			if (!checked) report.unchecked ??= inputs;
			return false;
		},
		slow(index) {
			report.slow.push(rowAt(index));
			return report.slow.length < tries;
		},
	});
	report.altered ??= alteration(true);
	run.inputs = undefined;
	report.reached = reached.values().toArray();
	return report;
};

const answer = async (message: Message): Promise<Omit<Reply, "id">> => {
	if ("load" in message) {
		delete process.env["QED_CHILD"];
		entry = message.load;
		({ replaced } = message);
		await import(entry);
		return { loaded: { entry, isPartial, files, links, changed: changed() } };
	}

	if ("look" in message) {
		const values = await Promise.all(message.look.map((source) => valueOf(source)));
		const known = new Map<object, number>();
		return {
			seen: values.map((value, index) => ({
				isReadable: isReadable(value, message.look[index]?.texts ?? {}),
				parts: partsOf(value, known),
			})),
		};
	}

	if ("replay" in message) {
		const sources = message.replay.constants;
		const constants = await Promise.all(sources.map((source) => valueOf(source)));
		const report = await replay(message.replay, constants);
		report.constants = constants.map((value, index) => shown(value, sources[index]!));
		return { replayed: report };
	}

	const { request } = message;
	const different = await sameText(request);
	if (different !== undefined) return { report: { ...NOTHING, different } };
	const roots = await Promise.all(
		[...(request.outside ? request.functions : []), ...(request.outside ?? [])].map(async ({ url, name, ...rest }) => ({
			name,
			value: await valueOf({ url, name }),
			isCode: "isClass" in rest && !rest.isClass,
		})),
	);
	const altered = roots.find(({ value, isCode }) => isCode && Object.keys(value as object).length > 0)?.name;
	if (altered !== undefined) return { report: { ...NOTHING, altered } };
	const rule = scopes.get(request.rule.url)?.(request.rule.code) as () => unknown;
	const report = await execute(request, rule, roots, (at) => {
		process.send?.({ id: message.id, at });
	});
	report.altered ??= changed();
	return { report };
};

const respond = async (message: Message): Promise<void> => {
	let reply: Omit<Reply, "id">;
	try {
		reply = await inTurn(() => answer(message));
	} catch (error) {
		reply = { error: describe(error) };
	}

	try {
		process.send?.({ id: message.id, ...reply });
	} catch {
		process.disconnect?.();
	}
};

if (process.send && process.env["QED_CHILD"]) {
	run.child = true;
	process.on("unhandledRejection", keepLate);
	const guard = new Worker(new URL("guard.js", import.meta.url), { workerData: process.ppid, execArgv: [], env: {} });
	guard.unref();
	process.on("disconnect", () => {
		guard.ref();
		guard.postMessage({ end: true });
	});
	process.on("message", (message: Message | Watch) => {
		if ("id" in message) void respond(message);
		else guard.postMessage(message);
	});
}
