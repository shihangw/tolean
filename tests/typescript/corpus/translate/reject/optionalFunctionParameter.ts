// expect: 2:27 an optional parameter of a function type is not supported
export function apply(f?: (x: bigint) => bigint): bigint { return 0n; }
