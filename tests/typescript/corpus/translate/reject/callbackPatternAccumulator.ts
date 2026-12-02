// expect: 3:10 'reduce' takes an arrow function with two parameters
export function f(xs: ReadonlyArray<[bigint, bigint]>): bigint {
  return xs.reduce(([a], x) => a, [0n, 0n]);
}
