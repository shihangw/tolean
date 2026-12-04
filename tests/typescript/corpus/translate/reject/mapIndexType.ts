// expect: 3:21 the callback parameter must have its expected argument type
export function f(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  return xs.map((x, i: bigint) => x);
}
