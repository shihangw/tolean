// expect: 5:16 may read only variables that hold a primitive or a function value
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint {
  const xs: bigint[] = [1n];
  return apply((v) => v + BigInt(xs.length), x);
}
