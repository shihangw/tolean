// expect: 2:26 a function type may stand only as the type of a parameter
export function a(f: (g: (x: bigint) => bigint) => bigint): bigint { return 0n; }
