// expect: 2:26 a parameter of a function type may not hold an object
export function g(f: (m: Map<string, bigint> | null) => bigint): bigint {
  return f(null);
}
