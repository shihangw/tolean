// expect: 3:21 this parameter must be a name, not an array pattern
export function f(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  return xs.map((x, [i]) => x);
}
