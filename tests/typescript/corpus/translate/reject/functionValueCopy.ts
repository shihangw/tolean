// expect: 2:65 a function value may only be called
export function a(f: (x: bigint) => bigint): bigint { const g = f; return g(1n); }
