// expect: 3:53 the function type takes 1 parameters
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint { return apply((v, w) => v, x); }
