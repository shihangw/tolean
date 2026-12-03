// expect: 3:44 is 0n
const D = 2n;
const A: ReadonlyArray<bigint> = [1n, 6n / (D - D)];
export function read(): ReadonlyArray<bigint> { return A; }
