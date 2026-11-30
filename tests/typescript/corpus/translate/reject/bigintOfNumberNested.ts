// expect: 2:47 BigInt(x) must be the whole value
export function f(x: number): bigint { return BigInt(x) + 1n; }
