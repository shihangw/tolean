// expect: 2:27 a parameter of a function type may not hold an object
export function g(f: (xs: bigint[]) => bigint, xs: bigint[]): bigint {
  return f(xs) + xs[0];
}
