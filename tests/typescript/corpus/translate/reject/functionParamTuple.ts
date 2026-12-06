// expect: 2:26 a parameter of a function type may not hold an object
export function g(f: (t: readonly [bigint, bigint]) => bigint): bigint {
  return f([1n, 2n]);
}
