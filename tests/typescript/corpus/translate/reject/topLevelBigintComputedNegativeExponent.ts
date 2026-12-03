// expect: 3:17 is negative
const ONE = 1n;
const P = 2n ** (ONE - 3n);
export function read(): bigint { return P; }
