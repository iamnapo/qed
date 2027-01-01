import { literal } from "./terms.ts";

export type Read = (key: string, entry: boolean) => string;
export type Guess = { text: string; term: (read: Read) => string };
export type Variable = { key: string; changed: boolean };
export type Row = { now: unknown[]; entry: unknown[] };
export type Table = { variables: Variable[]; rows: Row[]; steps: [from: number, to: number][] };

type Atom = Guess & { key: string; changed: boolean; values: bigint[] };
type Polynomial = { coefficients: [bigint, number[]][] };

const MODULI = [10n, 8n, 6n, 5n, 4n, 3n, 2n];
const MOST_TERMS = 40;
const SMALL = 10n;
const MOST_BITS = 1000;

const whole = (value: unknown): bigint | undefined => {
	if (typeof value === "bigint") return BigInt.asIntN(MOST_BITS, value) === value ? value : undefined;
	return Number.isInteger(value) ? BigInt(value as number) : undefined;
};

const gcd = (a: bigint, b: bigint): bigint => {
	let [x, y] = [a < 0n ? -a : a, b < 0n ? -b : b];
	while (y) [x, y] = [y, x % y];
	return x;
};

const reduce = (row: bigint[]): bigint[] => {
	let divisor = 0n;
	for (const value of row) divisor = gcd(divisor, value);
	return divisor > 1n ? row.map((value) => value / divisor) : row;
};

const solve = (columns: bigint[][], target: bigint[]): bigint[] | undefined => {
	const width = columns.length;
	const pivots: { row: bigint[]; column: number }[] = [];
	for (const [index, wanted] of target.entries()) {
		let row = [...columns.map((column) => column[index] ?? 0n), wanted];
		for (const pivot of pivots) {
			const factor = row[pivot.column] ?? 0n;
			const lead = pivot.row[pivot.column] ?? 1n;
			if (factor !== 0n) row = reduce(row.map((value, place) => value * lead - (pivot.row[place] ?? 0n) * factor));
		}

		const column = row.findIndex((value) => value !== 0n);
		if (column === -1) continue;
		if (column === width) return undefined;
		const lead = row[column] ?? 1n;
		for (const pivot of pivots) {
			const factor = pivot.row[column] ?? 0n;
			if (factor !== 0n)
				pivot.row = reduce(pivot.row.map((value, place) => value * lead - (row[place] ?? 0n) * factor));
		}

		pivots.push({ row, column });
	}

	if (pivots.length < width) return undefined;
	let scale = 1n;
	for (const { row, column } of pivots) {
		const lead = row[column] ?? 1n;
		scale = (scale * (lead < 0n ? -lead : lead)) / gcd(scale, lead);
	}

	const result = Array.from({ length: width + 1 }, () => 0n);
	result[width] = scale;
	for (const { row, column } of pivots) result[column] = ((row[width] ?? 0n) * scale) / (row[column] ?? 1n);
	return result.every((value) => value < 1_000_000_000n && value > -1_000_000_000n) ? result : undefined;
};

const monomials = (count: number, degree: number): number[][] => {
	let last: number[][] = [[]];
	const all: number[][] = [[]];
	for (let size = 1; size <= degree; size += 1) {
		last = last.flatMap((one) =>
			Array.from({ length: count }, (_, index) => index)
				.filter((index) => index >= (one.at(-1) ?? 0))
				.map((index) => [...one, index]));
		all.push(...last);
	}

	return all;
};

const sum = (terms: string[]): string => (terms.length === 1 ? (terms[0] ?? "0") : `(+ ${terms.join(" ")})`);

const polynomial = (atoms: Atom[], { coefficients }: Polynomial, read: Read): string => {
	const terms = coefficients.map(([coefficient, powers]) => {
		const factors = powers.map((index) => atoms[index]?.term(read) ?? "0");
		if (coefficient !== 1n || factors.length === 0) factors.unshift(literal(coefficient));
		return factors.length === 1 ? (factors[0] ?? "0") : `(* ${factors.join(" ")})`;
	});
	return terms.length === 0 ? "0" : sum(terms);
};

const show = (atoms: Atom[], { coefficients }: Polynomial): string =>
	coefficients
		.map(([coefficient, powers]) => [coefficient, ...powers.map((index) => atoms[index]?.text)].join("*"))
		.join(" + ") || "0";

const formulaFor = (target: Atom, others: Atom[]): Guess | undefined => {
	const counters = others.filter(({ changed }) => changed);
	const rest = others.filter(({ changed }) => !changed);
	const attempts: [Atom[], number][] = [[others, 1]];
	for (const degree of [2, 3, 4]) {
		for (const counter of counters) attempts.push([[counter], degree]);
		if (degree < 4) for (const counter of counters) for (const other of rest) attempts.push([[counter, other], degree]);
	}

	attempts.push([others, 2]);
	for (const [atoms, degree] of attempts) {
		const shapes = monomials(atoms.length, degree);
		if (shapes.length > MOST_TERMS || target.values.length < shapes.length + 3) continue;
		const columns = shapes.map((powers) =>
			target.values.map((_, row) => powers.reduce((total, index) => total * (atoms[index]?.values[row] ?? 0n), 1n)));
		const used = columns
			.map((_, index) => index)
			.filter((index) => index === 0 || columns[index]?.some((value) => value !== columns[index]?.[0]));
		const solved = solve(
			used.map((index) => columns[index] ?? []),
			target.values,
		);
		if (!solved) continue;
		const scale = solved.at(-1) ?? 1n;
		const formula: Polynomial = {
			coefficients: used
				.map((index, place): [bigint, number[]] => [solved[place] ?? 0n, shapes[index] ?? []])
				.filter(([coefficient]) => coefficient !== 0n),
		};
		return {
			text: `${scale}*${target.text} = ${show(atoms, formula)}`,
			term: (read) =>
				`(= ${scale === 1n ? target.term(read) : `(* ${literal(scale)} ${target.term(read)})`} ${polynomial(atoms, formula, read)})`,
		};
	}

	return undefined;
};

const atomsOf = ({ variables, rows }: Table): Atom[] => {
	const atoms: Atom[] = [];
	const add = (key: string, index: number, entry: boolean, changed: boolean): void => {
		const values = rows.map((row) => whole((entry ? row.entry : row.now)[index]));
		if (values.includes(undefined)) return;
		const same
			= entry && atoms.some((atom) => !atom.changed && atom.values.every((value, row) => value === values[row]));
		if (!same)
			atoms.push({
				key,
				changed,
				values: values as bigint[],
				text: entry ? `${key}@start` : key,
				term: (read) => read(key, entry),
			});
	};

	for (const [index, { key, changed }] of variables.entries()) if (!changed) add(key, index, false, false);
	for (const [index, { key, changed }] of variables.entries()) if (changed) add(key, index, false, true);
	for (const [index, { key, changed }] of variables.entries()) if (changed) add(key, index, true, false);
	return atoms;
};

const isConstant = (values: bigint[]): boolean => values.every((value) => value === values[0]);
const smallest = (values: bigint[]): bigint => {
	let least = values[0] ?? 0n;
	for (const value of values) if (value < least) least = value;
	return least;
};

const largest = (values: bigint[]): bigint => {
	let most = values[0] ?? 0n;
	for (const value of values) if (value > most) most = value;
	return most;
};

const ratioOf = (values: bigint[], others: bigint[]): bigint => {
	let most = 1n;
	for (const [row, value] of values.entries()) {
		const by = others[row] ?? 0n;
		const needed
			= by === 0n
				? value > 0n
					? 1000n
					: 1n
				: (value + by - 1n) / by;
		if (needed > most) most = needed;
	}

	return most;
};

const boundsFor = (atom: Atom, atoms: Atom[], fixed: boolean): Guess[] => {
	const found: Guess[] = [];
	const low = smallest(atom.values);
	const high = largest(atom.values);
	for (const bound of new Set([low, 1n, 0n, -1n])) {
		if (bound <= low && bound >= -SMALL && bound <= SMALL)
			found.push({ text: `${atom.text} >= ${bound}`, term: (read) => `(>= ${atom.term(read)} ${literal(bound)})` });
	}

	if (high <= SMALL)
		found.push({ text: `${atom.text} <= ${high}`, term: (read) => `(<= ${atom.term(read)} ${literal(high)})` });
	for (const other of atoms) {
		if (
			other === atom
			|| (other.changed && other.key < atom.key)
			|| (isConstant(other.values) && !other.changed && other.text.endsWith("@start"))
		)
			continue;
		const differences = atom.values.map((value, row) => value - (other.values[row] ?? 0n));
		const least = smallest(differences);
		const most = largest(differences);
		if (least >= -2n)
			for (const bound of new Set([least > 2n ? 0n : least, least >= 0n ? 0n : least]))
				found.push({
					text: `${atom.text} >= ${other.text} + ${bound}`,
					term: (read) => `(>= ${atom.term(read)} (+ ${other.term(read)} ${literal(bound)}))`,
				});
		if (most <= 2n)
			for (const bound of new Set([most < -2n ? 0n : most, most <= 0n ? 0n : most]))
				found.push({
					text: `${atom.text} <= ${other.text} + ${bound}`,
					term: (read) => `(<= ${atom.term(read)} (+ ${other.term(read)} ${literal(bound)}))`,
				});
	}

	if (fixed || isConstant(atom.values)) return found;
	const positive = atoms.filter(
		(other) => other !== atom && other.values.every((value) => value >= 0n) && !isConstant(other.values),
	);
	for (const [index, first] of positive.entries()) {
		const ratio = ratioOf(atom.values, first.values);
		if (ratio > 1n && ratio <= SMALL)
			found.push({
				text: `${atom.text} <= ${ratio}*${first.text}`,
				term: (read) => `(<= ${atom.term(read)} (* ${ratio} ${first.term(read)}))`,
			});
		for (const second of positive.slice(index)) {
			if (atom.values.every((value, row) => value <= (first.values[row] ?? 0n) * (second.values[row] ?? 0n)))
				found.push({
					text: `${atom.text} <= ${first.text}*${second.text}`,
					term: (read) => `(<= ${atom.term(read)} (* ${first.term(read)} ${second.term(read)}))`,
				});
		}
	}

	return found;
};

const remainderFor = (atom: Atom, rows: Row[], index: number): Guess | undefined => {
	const from = rows.map(({ entry }) => whole(entry[index]));
	if (from.includes(undefined) || isConstant(atom.values)) return undefined;
	const moved = atom.values.map((value, row) => value - (from[row] ?? 0n));
	const modulus = MODULI.find((one) => moved.every((value) => value % one === 0n));
	if (!modulus || moved.every((value) => value === 0n)) return undefined;
	return {
		text: `${atom.text} % ${modulus} is fixed`,
		term: (read) => `(= (mod (- ${read(atom.key, false)} ${read(atom.key, true)}) ${modulus}) 0)`,
	};
};

const flagsFor = ({ variables, rows }: Table, counters: Atom[]): Guess[] =>
	variables.flatMap(({ key, changed }, index): Guess[] => {
		const values = rows.map(({ now }) => now[index]);
		if (!changed || values.some((value) => typeof value !== "boolean")) return [];
		const found: Guess[] = [];
		for (const wanted of [true, false]) {
			const term = (read: Read): string => (wanted ? read(key, false) : `(not ${read(key, false)})`);
			if (values.every((value) => value === wanted)) {
				found.push({ text: `${key} is ${wanted}`, term });
				continue;
			}

			for (const counter of counters) {
				const start = variables.findIndex((one) => one.key === counter.key);
				if (rows.every(({ entry }, row) => values[row] === wanted || whole(entry[start]) === counter.values[row])) {
					found.push({
						text: `${key} is ${wanted}, or ${counter.text} hasn't moved`,
						term: (read) => `(or ${term(read)} (= ${read(counter.key, false)} ${read(counter.key, true)}))`,
					});
				}
			}
		}

		return found;
	});

const measuresFor = (atoms: Atom[], steps: Table["steps"]): Guess[] => {
	const moving = atoms.filter(({ changed }) => changed);
	const options: (Guess & { values: bigint[] })[] = [];
	for (const atom of moving) {
		options.push({ ...atom, text: atom.text });
		for (const other of atoms) {
			if (other === atom) continue;
			options.push({
				text: `${other.text} - ${atom.text}`,
				values: atom.values.map((value, row) => (other.values[row] ?? 0n) - value),
				term: (read) => `(- ${other.term(read)} ${atom.term(read)})`,
			});
			if (other.changed && other.key > atom.key)
				options.push({
					text: `${other.text} + ${atom.text}`,
					values: atom.values.map((value, row) => (other.values[row] ?? 0n) + value),
					term: (read) => `(+ ${other.term(read)} ${atom.term(read)})`,
				});
		}

		if (atom.values.some((value) => value < 0n))
			options.push({
				text: `|${atom.text}|`,
				values: atom.values.map((value) => (value < 0n ? -value : value)),
				term: (read) => `(abs ${atom.term(read)})`,
			});
		if (isConstant(atom.values)) continue;
		const low = smallest(atom.values);
		const high = largest(atom.values);
		options.push({
			text: `${high} - ${atom.text}`,
			values: atom.values.map((value) => high - value),
			term: (read) => `(- ${literal(high)} ${atom.term(read)})`,
		});
		if (low < 0n)
			options.push({
				text: `${atom.text} - ${low}`,
				values: atom.values.map((value) => value - low),
				term: (read) => `(- ${atom.term(read)} ${literal(low)})`,
			});
	}

	return options.filter(({ values }) =>
		steps.every(([from, to]) => (values[from] ?? 0n) >= 0n && (values[to] ?? 0n) < (values[from] ?? 0n)));
};

export const guess = (table: Table): { facts: Guess[]; measures: Guess[] } => {
	if (table.rows.length === 0) return { facts: [], measures: [] };
	const atoms = atomsOf(table);
	const moving = atoms.filter(({ changed }) => changed);
	const formulas: Guess[] = [];
	const solved = new Set<Atom>();
	for (const target of moving.toReversed()) {
		const formula = formulaFor(
			target,
			atoms.filter((atom) => atom !== target && !solved.has(atom)),
		);
		if (!formula) continue;
		formulas.push(formula);
		solved.add(target);
	}

	const bounds = moving.flatMap((atom) => {
		const index = table.variables.findIndex(({ key }) => key === atom.key);
		const remainder = remainderFor(atom, table.rows, index);
		return [...boundsFor(atom, atoms, solved.has(atom)), ...(remainder ? [remainder] : [])];
	});
	return { facts: [...formulas, ...bounds, ...flagsFor(table, moving)], measures: measuresFor(atoms, table.steps) };
};
