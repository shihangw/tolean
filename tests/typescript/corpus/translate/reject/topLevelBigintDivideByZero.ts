// expect: 2:16 is 0n
const A = 6n / 0n;
export function read(): bigint { return A; }
