// expect: 9:15 'as const' applies only to a literal
const BASE = 10;
const LIMIT = BASE * 2 + 1;
const HALF = LIMIT / 2;
const SHIFTED = BASE << 3 >> 1 >>> 0;
const MASK = BASE & 6 | 1 ^ 3;
const NEG = -BASE;
const NEGATIVE_ZERO = -(BASE - BASE);
const PAREN = (BASE + 1) as const;

export function numbers(): number { return LIMIT + HALF + NEG + PAREN + SHIFTED + MASK; }
export function negativeZero(): number { return NEGATIVE_ZERO; }
export function scaled(n: number): number { return n * LIMIT - HALF; }
