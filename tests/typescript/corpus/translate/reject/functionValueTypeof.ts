// expect: 2:69 a function value may only be called
export function a(f: (x: bigint) => bigint): string { return typeof f; }
