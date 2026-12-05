// expect: 2:89 a function value may only be called
export function a(f: (x: bigint) => bigint, g: (x: bigint) => bigint): boolean { return f === g; }
