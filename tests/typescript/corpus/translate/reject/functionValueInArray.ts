// expect: 2:67 a function value may only be called
export function a(f: (x: bigint) => bigint): bigint { const fs = [f]; return 1n; }
