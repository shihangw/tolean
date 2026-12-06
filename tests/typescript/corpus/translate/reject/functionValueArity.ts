// expect: 2:62 'f' takes 1 arguments
export function a(f: (x: bigint) => bigint): bigint { return f(1n, 2n); }
