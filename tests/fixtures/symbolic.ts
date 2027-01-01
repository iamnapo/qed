import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { parse, type Node } from "acorn";

import { Executor } from "../../source/execute.ts";
import { boxesOf, samplesOf } from "../../source/inputs.ts";
import { double, DOUBLES, type Numbers } from "../../source/model.ts";
import { findRule, placeOf, Program, Reader } from "../../source/reader.ts";
import { replayOf } from "../../source/replay.ts";
import { replay } from "../../source/trace.ts";

import type { Loaded, Place } from "../../source/child.ts";
import type { Solver } from "../../source/z3.ts";

const IMPORT = /^import .* from "(.*)";$/gm;

export const load = (url: string, text = readFileSync(fileURLToPath(url), "utf8")): Loaded => {
	const loaded: Loaded = { entry: url, isPartial: false, files: { [url]: text }, links: {}, changed: undefined };
	for (const [, specifier = ""] of text.matchAll(IMPORT)) {
		const target
			= specifier.startsWith(".") || specifier.startsWith("file:") ? new URL(specifier, url).href : specifier;
		loaded.links[`${url} ${specifier}`] = target;
		if (!target.startsWith("file:") || target.endsWith("/source/index.js")) continue;
		const inner = load(target);
		Object.assign(loaded.files, inner.files);
		Object.assign(loaded.links, inner.links);
	}

	return loaded;
};

export type Site = Place & { rule: string };

export const proofsIn = (url: string, text: string): Site[] => {
	const places: Site[] = [];
	const visit = (value: unknown): void => {
		if (typeof value !== "object" || value === null) return;
		const node = value as Node & { callee?: Node & { name?: string }; arguments?: Node[] };
		if (node.type === "CallExpression" && node.callee?.name === "proof")
			places.push({ ...placeOf(node.callee), rule: text.slice(node.arguments?.[0]?.start, node.arguments?.[0]?.end) });
		for (const child of Object.values(value)) visit(child);
	};

	visit(parse(text, { ecmaVersion: "latest", locations: true, sourceFile: url, sourceType: "module" }));
	return places;
};

export const follow = async (
	loaded: Loaded,
	site: Site,
	solver: Solver,
	numbers: Numbers,
	unroll: boolean,
): Promise<Executor> => {
	const program = new Program(loaded);
	const { rule, outer } = findRule(program, site, site.rule);
	const { reading } = new Reader(program, rule, outer);
	if (reading.runOnly) throw reading.runOnly;
	const copy = replayOf(reading, program);
	const values = reading.constants.map(({ node }): unknown => (0, eval)(program.textOf(node)));
	const run = (rows: unknown[][]): ReturnType<typeof replay> =>
		replay({ ...copy.copy, certain: false, recursive: reading.recursive, steps: 5000, rows }, values);

	const boxes = boxesOf(reading, new Map(reading.constants.map(({ node }, index) => [node, values[index]])));
	const samples = samplesOf(reading.inputs, boxes, []);
	const { runs } = await run(samples);
	const kept = samples.filter((_, index) => runs[index]?.outcome !== "left out").slice(0, 100);
	if (numbers === double) for (const line of DOUBLES) solver.declare(line);
	const executor = new Executor({ program, reading, numbers, solver, replay: copy, traces: await run(kept), unroll });
	await executor.run();
	return executor;
};
