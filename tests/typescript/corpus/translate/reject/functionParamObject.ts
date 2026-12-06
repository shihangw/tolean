// expect: 3:26 a parameter of a function type may not hold an object
interface P { x: bigint }
export function g(f: (p: P) => bigint, p: P): bigint {
  const n = f(p);
  return n + p.x;
}
