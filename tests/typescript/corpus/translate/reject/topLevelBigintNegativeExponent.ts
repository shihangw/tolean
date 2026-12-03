// expect: 2:17 needs a bigint literal exponent
const A = 2n ** -1n;
export function read(): bigint { return A; }
