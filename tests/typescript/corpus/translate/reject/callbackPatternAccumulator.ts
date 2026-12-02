// expect: 3:21 this parameter must be a name, not an array pattern
export function f(xs: ReadonlyArray<[bigint, bigint]>): bigint {
  return xs.reduce(([a], x) => a, [0n, 0n]);
}
