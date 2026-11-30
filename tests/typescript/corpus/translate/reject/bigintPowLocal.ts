// expect: 3:3 a local function may not throw
export function f(a: bigint, b: bigint): bigint {
  function g(): bigint { return a ** b; }
  return g();
}
