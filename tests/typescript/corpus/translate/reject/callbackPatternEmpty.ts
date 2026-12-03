// expect: 3:19 an empty array pattern is not supported
export function f(xs: ReadonlyArray<[bigint, bigint]>): ReadonlyArray<bigint> {
  return xs.map(([]) => 0n);
}
