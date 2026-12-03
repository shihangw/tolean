// expect: 3:31 is negative
const D = 2n;
const A = D > 1n ? 1n : 2n ** (1n - D);
export function read(): bigint { return A; }
