export const literal = (value: bigint | number): string =>
	value < 0 ? `(- ${-BigInt(value)})` : String(BigInt(value));

export const not = (term: string): string => {
	if (term === "true") return "false";
	if (term === "false") return "true";
	return term.startsWith("(not ") ? term.slice(5, -1) : `(not ${term})`;
};

export const and = (terms: readonly string[]): string => {
	const kept = [...new Set(terms)].filter((term) => term !== "true");
	if (kept.includes("false")) return "false";
	return kept.length < 2 ? (kept[0] ?? "true") : `(and ${kept.join(" ")})`;
};

export const or = (terms: readonly string[]): string => {
	const kept = [...new Set(terms)].filter((term) => term !== "false");
	if (kept.includes("true")) return "true";
	return kept.length < 2 ? (kept[0] ?? "false") : `(or ${kept.join(" ")})`;
};

export const implies = (left: string, right: string): string => {
	if (left === "true" || right === "true") return right;
	return left === "false" ? "true" : `(=> ${left} ${right})`;
};

export const ite = (test: string, yes: string, no: string): string => {
	if (test === "true" || yes === no) return yes;
	if (no === "false" || no === test) return and([test, yes]);
	if (yes === "true" || yes === test) return or([test, no]);
	return test === "false" ? no : `(ite ${test} ${yes} ${no})`;
};
