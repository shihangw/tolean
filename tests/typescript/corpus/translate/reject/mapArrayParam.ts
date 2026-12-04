// expect: 3:17 'map' does not support this callback parameter count or array pattern
export function f(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  return xs.map((x, i, all) => x);
}
