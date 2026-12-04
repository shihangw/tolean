const TWO = 1n + 1n;
const THREE = TWO + 1n;
const MINUS_TWO = -TWO;
const SIX = TWO * THREE;
const QUOTIENT = 13n / (SIX - THREE);
const NEG_QUOTIENT = -7n / TWO;
const NEG_DIVISOR = 7n / MINUS_TWO;
const REMAINDER = 13n % THREE;
const NEG_REMAINDER = -7n % TWO;
const REMAINDER_NEG_DIVISOR = 7n % MINUS_TWO;
const CUBE = TWO ** THREE;
const ZERO_POWER = SIX ** (TWO - TWO);
const NESTED = (SIX / TWO) ** (SIX % 4n) + 1n;

export function quotient(): bigint { return QUOTIENT; }
export function negQuotient(): bigint { return NEG_QUOTIENT; }
export function negDivisor(): bigint { return NEG_DIVISOR; }
export function remainder(): bigint { return REMAINDER; }
export function negRemainder(): bigint { return NEG_REMAINDER; }
export function remainderNegDivisor(): bigint { return REMAINDER_NEG_DIVISOR; }
export function powers(): bigint { return CUBE * 1000n + ZERO_POWER * 100n + NESTED; }
