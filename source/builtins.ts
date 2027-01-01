const ERRORS = [
	"AggregateError",
	"Error",
	"EvalError",
	"RangeError",
	"ReferenceError",
	"SyntaxError",
	"TypeError",
	"URIError",
];
const TYPED = [
	"BigInt64Array",
	"BigUint64Array",
	"Float32Array",
	"Float64Array",
	"Int16Array",
	"Int32Array",
	"Int8Array",
	"Uint16Array",
	"Uint32Array",
	"Uint8Array",
	"Uint8ClampedArray",
];
export const EXACT = new Set([
	"abs",
	"ceil",
	"clz32",
	"floor",
	"fround",
	"imul",
	"max",
	"min",
	"round",
	"sign",
	"trunc",
]);
const STATICS: Record<string, string[] | undefined> = {
	Array: ["from", "isArray", "of"],
	BigInt: ["asIntN", "asUintN"],
	Date: ["UTC", "parse"],
	Error: ["captureStackTrace"],
	JSON: ["parse", "stringify"],
	Map: ["groupBy"],
	Math: Object.getOwnPropertyNames(Math).filter(
		(name) => name !== "random" && typeof Reflect.get(Math, name) === "function",
	),
	Number: ["isFinite", "isInteger", "isNaN", "isSafeInteger", "parseFloat", "parseInt"],
	Object: [
		"assign",
		"create",
		"entries",
		"freeze",
		"fromEntries",
		"getOwnPropertyNames",
		"groupBy",
		"hasOwn",
		"is",
		"isExtensible",
		"isFrozen",
		"isSealed",
		"keys",
		"preventExtensions",
		"seal",
		"values",
	],
	Promise: ["all", "allSettled", "any", "race", "reject", "resolve", "try", "withResolvers"],
	String: ["fromCharCode", "fromCodePoint", "raw"],
	console: ["debug", "error", "info", "log", "warn"],
};
const FUNCTIONS = new Set([
	"BigInt",
	"Boolean",
	"Number",
	"String",
	"decodeURI",
	"decodeURIComponent",
	"encodeURI",
	"encodeURIComponent",
	"isFinite",
	"isNaN",
	"parseFloat",
	"parseInt",
	"structuredClone",
]);

export const MODULES: Record<string, string[] | undefined> = {
	"node:crypto": ["createHash"],
	"node:path": [
		"basename",
		"delimiter",
		"dirname",
		"extname",
		"format",
		"isAbsolute",
		"join",
		"normalize",
		"parse",
		"sep",
	],
	"node:url": ["fileURLToPath"],
	"node:util": ["format", "inspect", "isDeepStrictEqual", "stripVTControlCharacters"],
};

export const MATHS = new Set(["abs", "ceil", "floor", "max", "min", "sqrt", "trunc"]);
export const CHECKS = new Set(["isInteger", "isSafeInteger"]);
export const CLASSES = new Set([
	...ERRORS,
	...TYPED,
	"Array",
	"Date",
	"Map",
	"Object",
	"Promise",
	"RegExp",
	"Set",
	"URL",
	"URLSearchParams",
	"WeakMap",
	"WeakSet",
]);
export const HIDDEN = new Set([
	"__defineGetter__",
	"__defineSetter__",
	"__lookupGetter__",
	"__lookupSetter__",
	"__proto__",
	"constructor",
	"prototype",
	"stack",
]);
export const CHANGERS = new Set([
	"add",
	"clear",
	"copyWithin",
	"delete",
	"fill",
	"pop",
	"push",
	"reverse",
	"set",
	"shift",
	"sort",
	"splice",
	"unshift",
]);

export const LOCAL = "dates and local texts use the time zone and the language of this machine";

export const placeNow = (): string => JSON.stringify(["TZ", "LC_ALL", "LANG"].map((name) => process.env[name]));

export const rounds = (name: string): string =>
	`\`${name}\` rounds as it does in this version of V8, ${process.versions.v8}. JavaScript leaves that to the engine`;

export const isKnown = (name: string): boolean => {
	const [owner = "", method] = name.split(".", 2);
	return method === undefined ? FUNCTIONS.has(name) : (STATICS[owner]?.includes(method) ?? false);
};

export const textOf: (code: unknown) => string = Function.prototype.call.bind(
	Reflect.get(Function.prototype, "toString"),
);
const ALIASES: Record<string, string> = {
	"Array.prototype[Symbol.iterator]": "values",
	"Date.prototype.toGMTString": "toUTCString",
	"Map.prototype[Symbol.iterator]": "entries",
	"Set.prototype.keys": "values",
	"Set.prototype[Symbol.iterator]": "values",
	"String.prototype.trimLeft": "trimStart",
	"String.prototype.trimRight": "trimEnd",
	"the prototype of typed arrays.toString": "toString",
	"the prototype of typed arrays[Symbol.iterator]": "values",
};

const isNative = (value: unknown, name: string): boolean => {
	const text = typeof value === "function" ? textOf(value) : "";
	return text === `function ${name}() { [native code] }` || text === `function get ${name}() { [native code] }`;
};

const isChanged = (owner: object, key: PropertyKey, path: string): boolean => {
	if (["constructor", "prepareStackTrace", "prototype", "stackTraceLimit"].includes(String(key))) return false;
	const property = Object.getOwnPropertyDescriptor(owner, key);
	const value: unknown = property?.value;
	const name = ALIASES[path] ?? (typeof key === "symbol" ? `[${key.description}]` : String(key));
	const getter: unknown = property && Reflect.get(property, "get");
	if (getter) return !isNative(getter, name);
	return typeof value === "function" ? !isNative(value, name) : property?.enumerable === true;
};

const iteratorOf = (iterable: Iterable<unknown>): object =>
	Object.getPrototypeOf(iterable[Symbol.iterator]()) as object;
const classes = [...CLASSES, "BigInt", "Boolean", "Function", "Iterator", "Number", "String"].filter(
	(name) => !name.startsWith("URL"),
);
const owners: [name: string, owner: object][] = [
	...classes.map((name): [string, object] => [
		`${name}.prototype`,
		(Reflect.get(globalThis, name) as { prototype: object }).prototype,
	]),
	["the prototype of typed arrays", Object.getPrototypeOf(Uint8Array.prototype) as object],
	...[...classes, "JSON", "Math"].map((name): [string, object] => [name, Reflect.get(globalThis, name) as object]),
	["the iterator of arrays", iteratorOf([])],
	["the iterator of maps", iteratorOf(new Map())],
	["the iterator of sets", iteratorOf(new Set())],
	["the iterator of strings", iteratorOf("")],
];
const names = new Map(owners.map(([name, owner]) => [owner, name]));
names.set(Function.prototype, "Function.prototype");

export const isBuiltIn = (value: object): string | undefined => names.get(value);

const globals = [...new Set([...classes, ...Object.keys(STATICS), ...FUNCTIONS])]
	.filter((name) => name !== "structuredClone" && name !== "console")
	.map((name): [string, unknown] => [name, Reflect.get(globalThis, name)]);

export const changed = (): string | undefined => {
	for (const [name, value] of globals)
		if (Reflect.get(globalThis, name) !== value || (typeof value === "function" && !isNative(value, name))) return name;
	for (const [name, owner] of owners) {
		for (const key of Reflect.ownKeys(owner)) {
			const path = typeof key === "symbol" ? `${name}[${key.description}]` : `${name}.${key}`;
			if (isChanged(owner, key, path)) return path;
		}
	}

	return undefined;
};
