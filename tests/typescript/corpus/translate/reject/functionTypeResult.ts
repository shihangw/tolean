// expect: 2:46 a function type may stand only as the type of a parameter
export function a(f: (x: bigint) => bigint): (x: bigint) => bigint { return f; }
