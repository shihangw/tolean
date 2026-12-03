const BIG = 3n;
const TEN = BIG * BIG + 1n;
const QUOTIENT = (TEN + 3n) / 4n;
const NEG_QUOTIENT = -7n / 2n;
const NEG_DIVISOR = 7n / -(2n);
const REMAINDER = TEN % 4n;
const NEG_REMAINDER = -7n % 2n;
const REMAINDER_NEG_DIVISOR = 7n % -2n;
const CUBE = BIG ** 3n;
const NEG_SQUARE = (-BIG) ** (2n);
const NEG_CUBE = (-BIG) ** 3n;
const ONE = TEN ** 0n;

export function quotient(): bigint { return QUOTIENT; }
export function negQuotient(): bigint { return NEG_QUOTIENT; }
export function negDivisor(): bigint { return NEG_DIVISOR; }
export function remainder(): bigint { return REMAINDER; }
export function negRemainder(): bigint { return NEG_REMAINDER; }
export function remainderNegDivisor(): bigint { return REMAINDER_NEG_DIVISOR; }
export function powers(): bigint { return CUBE * 1000000n + NEG_SQUARE * 1000n + NEG_CUBE + ONE; }
