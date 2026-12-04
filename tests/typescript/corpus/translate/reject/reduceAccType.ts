// expect: 3:21 the callback parameter must have its expected argument type
export function f(xs: ReadonlyArray<bigint>): bigint {
  return xs.reduce((acc: number, x) => acc + x, 0n);
}
