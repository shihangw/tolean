// expect: 5:16 may not read the local function 'g'
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint {
  function g(y: bigint): bigint { return y + 1n; }
  return apply((v) => g(v), x);
}
