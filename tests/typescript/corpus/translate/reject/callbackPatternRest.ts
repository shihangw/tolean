// expect: 3:18 rest elements in callback array patterns are not supported
export function f(xs: ReadonlyArray<[bigint, bigint]>): ReadonlyArray<bigint> {
  return xs.map(([a, ...r]) => a);
}
