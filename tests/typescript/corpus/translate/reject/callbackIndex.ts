// expect: 3:20 'filter' does not support this callback parameter count or array pattern
export function f(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  return xs.filter((x, i) => x > 0n);
}
