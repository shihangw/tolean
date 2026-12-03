// expect: 2:11 nonzero bigint literal divisor (JS throws on 0n)
const A = 6n / 0n;
export function read(): bigint { return A; }
