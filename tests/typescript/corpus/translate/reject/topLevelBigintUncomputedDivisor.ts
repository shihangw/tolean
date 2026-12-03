// expect: 3:16 must be bigint arithmetic
const N = 2;
const Q = 6n / (N > 1 ? 2n : 3n);
export function read(): bigint { return Q; }
