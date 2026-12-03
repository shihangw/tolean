// expect: 3:49 is 0n
const D = 1n - 1n;
const [A, B]: readonly [bigint, bigint] = [6n / D, 0n];
export function read(): bigint { return A; }
