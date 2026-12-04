// A destructuring constant uses the same computed guards as a plain one.
const D = 2n ** 2n;
const [QUOTIENT, POWER]: readonly [bigint, bigint] = [-100n / D, 7n ** (D - 3n)];
const [REMAINDER, , NESTED]: readonly [bigint, string, bigint] = [101n % (D - 1n), "skip", D > 3n ? 9n / (D - 1n) : 0n];

export function quotient(): bigint { return QUOTIENT; }
export function power(): bigint { return POWER; }
export function remainder(): bigint { return REMAINDER; }
export function nested(): bigint { return NESTED; }
