export const LAST_PAGE = 40 + 2;

export const clamp = (value: number, low: number, high: number): number => Math.max(low, Math.min(value, high));

export const sumTo = (n: number): number => {
	let sum = 0;
	for (let i = 1; i <= n; i += 1) sum += i;
	return sum;
};

export const sumOfSquares = (n: number): number => {
	let sum = 0;
	for (let i = 1; i <= n; i += 1) sum += i ** 2;
	return sum;
};

export const sumDown = (n: number): number => (n === 0 ? 0 : n + sumDown(n - 1));

export const gcd = (a: number, b: number): number => {
	let [x, y] = [a, b];
	while (y !== 0) [x, y] = [y, x % y];
	return x;
};

export const gcdOfLargest = (a: number, b: number): number => {
	let [x, y] = a > b ? [a, b] : [b, a];
	while (x % y !== 0) [x, y] = [y, x % y];
	return y;
};
