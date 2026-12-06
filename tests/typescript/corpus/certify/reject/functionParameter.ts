// expect: cannot encode the parameter f
export function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
