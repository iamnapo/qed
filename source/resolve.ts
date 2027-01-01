import { existsSync, readFileSync, statSync } from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const ENDINGS = ["", ".ts", ".mts", ".js", ".mjs", "/index.ts", "/index.js"];

const above = (from: string, names: readonly string[]): string | undefined => {
	for (let folder = path.dirname(from); ; folder = path.dirname(folder)) {
		const found = names.map((name) => path.join(folder, name)).find((file) => existsSync(file));
		if (found || folder === path.dirname(folder)) return found;
	}
};

const pathsIn = (file: string, specifier: string): string[] => {
	type Config = {
		extends?: string | string[];
		compilerOptions?: { baseUrl?: string; paths?: Record<string, string[]> };
	};
	const config = (0, eval)(`(${readFileSync(file, "utf8")})`) as Config;
	const { compilerOptions: { baseUrl = ".", paths } = {}, extends: bases = [] } = config;
	const folder = path.resolve(path.dirname(file), baseUrl);
	const found = Object.entries(paths ?? {}).flatMap(([pattern, targets]) => {
		const [start = "", end] = pattern.split("*", 2);
		if (end === undefined) return pattern === specifier ? targets : [];
		if (!specifier.startsWith(start) || !specifier.endsWith(end)) return [];
		const middle = specifier.slice(start.length, specifier.length - end.length);
		return targets.map((target) => target.replace("*", () => middle));
	});
	if (paths) return found.map((target) => path.resolve(folder, target));
	return [bases].flat().flatMap((base) => {
		const next = base.startsWith(".") ? path.resolve(path.dirname(file), base) : createRequire(file).resolve(base);
		return pathsIn(path.extname(next) ? next : `${next}.json`, specifier);
	});
};

export const guess = (specifier: string, parent: string): string | undefined => {
	if (!parent.startsWith("file:")) return undefined;
	const from = fileURLToPath(parent);
	const config = above(from, ["tsconfig.json", "jsconfig.json"]);
	const targets
		= /^\.{0,2}\//.test(specifier)
			? [path.resolve(path.dirname(from), specifier)]
			: config
				? pathsIn(config, specifier)
				: [];
	const file = targets
		.flatMap((target) => [...ENDINGS.map((ending) => target + ending), target.replace(/\.(m?)js$/, ".$1ts")])
		.find((one) => statSync(one, { throwIfNoEntry: false })?.isFile());
	return file && pathToFileURL(file).href;
};
