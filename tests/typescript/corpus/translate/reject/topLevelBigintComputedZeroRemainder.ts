// expect: 3:16 is 0n
const TWO = 2n;
const R = 6n % (TWO - TWO);
export function read(): bigint { return R; }
