// expect: 3:40 unsupported expression
export function a(f: (x: bigint) => bigint): bigint { return f(1n); }
export function c(): bigint { return a((x) => x); }
