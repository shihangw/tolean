// expect: 5:16 a function value may not change 'n'
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint {
  let n = 0n;
  return apply((v) => (n = v), x);
}
