import { parse, type AnyNode, type Node, type Statement } from "acorn";

import { childrenOf, declaredIn, visit } from "./syntax.ts";

const usedIn = (node: AnyNode): string[] => {
	if (node.type === "Identifier") return [node.name];
	const isName = (child: AnyNode): boolean => {
		if (node.type === "MemberExpression") return !node.computed && child === node.property;
		if (node.type === "Property" || node.type === "MethodDefinition" || node.type === "PropertyDefinition")
			return !node.computed && child === node.key && !("shorthand" in node && node.shorthand);
		return false;
	};

	return childrenOf(node)
		.filter((child) => !isName(child))
		.flatMap((child) => usedIn(child));
};

export const neededIn = (text: string): { code: string; isPartial: boolean } => {
	const root = parse(text, { allowHashBang: true, ecmaVersion: "latest", sourceType: "module" });
	const places = new Map<string, Node>();
	const proofs = new Set<string>();
	for (const statement of root.body) {
		if (statement.type === "ImportDeclaration") {
			for (const specifier of statement.specifiers) {
				places.set(specifier.local.name, statement);
				if (specifier.type === "ImportSpecifier" && (specifier.imported as { name?: string }).name === "proof")
					proofs.add(specifier.local.name);
			}
		} else {
			const declaration = (statement as { declaration?: Statement | null }).declaration ?? statement;
			for (const { name } of declaredIn([declaration])) places.set(name, statement);
		}
	}

	const kept = new Set<Node>();
	const keep = (node: AnyNode): void => {
		for (const name of usedIn(node)) {
			const place = places.get(name);
			if (!place || kept.has(place)) continue;
			kept.add(place);
			keep(place as AnyNode);
		}
	};

	visit(root, (node) => {
		if (node.type !== "CallExpression") return true;
		const { callee } = node;
		const isProof
			= callee.type === "MemberExpression"
				? (callee.property as { name?: string }).name === "proof"
				: callee.type === "Identifier" && proofs.has(callee.name);
		if (isProof) keep(node);
		return true;
	});
	let code = text.slice(0, root.body[0]?.start);
	for (const [index, statement] of root.body.entries()) {
		const part = text.slice(statement.start, root.body[index + 1]?.start);
		code
			+= kept.has(statement) ? part : part.replaceAll(/[^\n\r\u{2028}\u{2029}]+/gu, (line) => " ".repeat(line.length));
	}

	const isPartial = root.body.some(
		(statement) =>
			"source" in statement
			&& statement.source
			&& !kept.has(statement)
			&& /^(?!node:)(?:[#./]|\w+:)/.test(String(statement.source.value)),
	);
	return { code, isPartial };
};
