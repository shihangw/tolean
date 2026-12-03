// expect: 3:22 expected
export function f(xs: ReadonlyArray<[string, bigint]>): ReadonlyArray<number> {
  return xs.map(([k]): number => 1);
}
