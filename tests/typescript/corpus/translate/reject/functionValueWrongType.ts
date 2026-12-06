// expect: 3:64 the argument does not have the parameter's type
export function b(f: (x: string) => bigint): bigint { return f("a"); }
export function a(f: (x: bigint) => bigint): bigint { return b(f); }
