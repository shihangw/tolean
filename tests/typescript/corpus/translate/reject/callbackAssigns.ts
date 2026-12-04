// expect: 4:23 a callback may not change captured variables
export function f(xs: ReadonlyArray<bigint>): boolean {
  let last = 0n;
  return xs.some(x => (last = x) > 0n);
}
