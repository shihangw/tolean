// expect: 5:17 in a callback branch that continues is not supported
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint {
  return apply((v) => {
    if (v < 0n) throw new Error("negative");
    return v;
  }, x);
}
