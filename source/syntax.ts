import type {
	AnonymousClassDeclaration,
	AnonymousFunctionDeclaration,
	AnyNode,
	ArrowFunctionExpression,
	ClassDeclaration,
	ClassExpression,
	Expression,
	FunctionDeclaration,
	FunctionExpression,
	Identifier,
	Node,
	Pattern,
	Statement,
} from "acorn";

export type FunctionNode
	= AnonymousFunctionDeclaration | ArrowFunctionExpression | FunctionDeclaration | FunctionExpression;
export type ClassNode = AnonymousClassDeclaration | ClassDeclaration | ClassExpression;

const isNode = (value: unknown): value is AnyNode =>
	typeof value === "object" && value !== null && "type" in value && "start" in value;
export const childrenOf = (node: Node): AnyNode[] =>
	Object.values(node)
		.flat()
		.filter((value) => isNode(value));
export const isFunction = (node: Node | null | undefined): node is FunctionNode =>
	["ArrowFunctionExpression", "FunctionDeclaration", "FunctionExpression"].includes(node?.type ?? "");

export const isClass = (node: Node | null | undefined): node is ClassNode =>
	node?.type === "ClassDeclaration" || node?.type === "ClassExpression";

export const visit = (node: Node, enter: (node: AnyNode) => boolean): void => {
	if (enter(node as AnyNode)) for (const child of childrenOf(node)) visit(child, enter);
};

export const bindingsIn = (pattern: Pattern): Identifier[] => {
	switch (pattern.type) {
		case "Identifier": {
			return [pattern];
		}

		case "ArrayPattern": {
			return pattern.elements.flatMap((element) => (element ? bindingsIn(element) : []));
		}

		case "ObjectPattern": {
			return pattern.properties.flatMap((property) =>
				bindingsIn(property.type === "RestElement" ? property.argument : property.value));
		}

		case "AssignmentPattern": {
			return bindingsIn(pattern.left);
		}

		case "RestElement": {
			return bindingsIn(pattern.argument);
		}

		default: {
			return [];
		}
	}
};

export const namesIn = (pattern: Pattern): string[] => bindingsIn(pattern).map(({ name }) => name);

export type Declared = {
	name: string;
	kind: string;
	id: Identifier;
	node: FunctionDeclaration | undefined;
	init: Expression | null | undefined;
};

export const declaredIn = (body: readonly Node[]): Declared[] =>
	(body as Statement[]).flatMap((statement): Declared[] => {
		if ("id" in statement && !statement.id) return [];
		if (statement.type === "FunctionDeclaration")
			return [{ name: statement.id.name, kind: "function", id: statement.id, node: statement, init: undefined }];
		if (statement.type === "ClassDeclaration")
			return [{ name: statement.id.name, kind: "class", id: statement.id, node: undefined, init: undefined }];
		if (statement.type !== "VariableDeclaration") return [];
		return statement.declarations.flatMap(({ id, init }) =>
			bindingsIn(id).map((binding) => ({
				name: binding.name,
				kind: statement.kind,
				id: binding,
				node: undefined,
				init: id.type === "Identifier" ? init : undefined,
			})));
	});
