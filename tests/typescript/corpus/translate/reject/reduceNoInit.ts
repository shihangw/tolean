// expect: 4:10 'reduce' needs an initial value
// Without an initial value, reduce throws on an empty array.
export function f(xs: ReadonlyArray<bigint>): bigint {
  return xs.reduce((a, x) => a + x);
}
