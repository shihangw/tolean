// expect: 2:26 function types are not translated yet
export function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
