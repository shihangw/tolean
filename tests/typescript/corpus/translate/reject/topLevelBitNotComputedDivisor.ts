// expect: 3:11 must be a constant expression
const D = 2n;
const A = ~(6n / D);
export function read(): bigint { return A; }
