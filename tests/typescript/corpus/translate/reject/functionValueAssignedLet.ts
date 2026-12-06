// expect: 3:1 a function value reads a variable that this function assigns
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint {
  let k = 1n;
  k = 2n;
  return apply((v) => v + k, x);
}
