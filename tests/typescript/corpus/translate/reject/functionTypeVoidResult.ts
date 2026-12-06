// expect: 2:22 a void result is not supported
export function a(f: (x: bigint) => void): bigint { return 0n; }
