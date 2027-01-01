import { isMainThread } from "node:worker_threads";

import type { Report } from "./child.ts";

type Run = { child: boolean; inputs: unknown[] | undefined; next: number; outcome: unknown };

export const run: Run = { child: false, inputs: undefined, next: 0, outcome: undefined };

export const STARTED = isMainThread ? performance.timeOrigin : Date.now();
export const LEFT_OUT = new Error("left out");

export const NOTHING: Report = {
	different: undefined,
	altered: undefined,
	failure: undefined,
	hidden: undefined,
	slow: [],
	pending: undefined,
	reached: [],
	unchecked: undefined,
	kept: [],
};
