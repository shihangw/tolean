// expect: 3:18 the tuple has only 2 elements
export function f(xs: ReadonlyArray<[bigint, bigint]>): ReadonlyArray<bigint> {
  return xs.map(([a, b, c]) => a);
}
