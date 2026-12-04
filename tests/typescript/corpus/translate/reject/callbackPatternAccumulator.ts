// expect: 3:20 'reduce' does not support this callback parameter count or array pattern
export function f(xs: ReadonlyArray<[bigint, bigint]>): bigint {
  return xs.reduce(([a], x) => a, [0n, 0n]);
}
