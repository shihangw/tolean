// expect: 3:60 does not give a value of the function type's result
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint { return apply((v) => "s", x); }
