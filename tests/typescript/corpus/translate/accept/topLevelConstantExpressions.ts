const BASE = 10;
const LIMIT = BASE * 2 + 1;
const HALF = LIMIT / 2;
const SHIFTED = BASE << 3 >> 1 >>> 0;
const MASK = BASE & 6 | 1 ^ 3;
const BIG = 3n;
const BIGGER = BIG * BIG - 1n + 2n;
const BIG_BITS = (BIG & 1n) | (BIG ^ 6n) | (BIG << 2n) | (BIG >> 1n);
const NAME = "tier";
const LABEL = NAME + "-" + LIMIT + "-" + BIG + "-" + true;
const SMALL = LIMIT < 30;
const ORDERED = BASE >= 10 && BASE <= 10 && BASE > 9;
const BIG_ORDER = BIG > 2n && BIG <= 3n && BIG >= 3n && BIG < 4n;
const TEXT_ORDER = NAME < "zz" && NAME > "a" && NAME <= "tier" && NAME >= "tier";
const SAME = NAME === "tier" && BIG === 3n && SMALL === true;
const OTHER = BASE !== 3 && BIG !== 4n && NAME !== "x";
const BOTH = SMALL && !SAME;
const EITHER = !SMALL || OTHER;
const PICK = SMALL ? "small" : "large";
const NEG = -BASE;
const BIG_NEG = -BIG;
const NEGATIVE_ZERO = -(BASE - BASE);
const PAREN = (BASE + 1) as const;

export function label(): string { return LABEL + PICK; }
export function numbers(): number { return LIMIT + HALF + NEG + PAREN + SHIFTED + MASK; }
export function negativeZero(): number { return NEGATIVE_ZERO; }
export function bigints(): bigint { return BIGGER + BIG_NEG + BIG_BITS; }
export function flags(): boolean { return BOTH || (EITHER && ORDERED && BIG_ORDER && TEXT_ORDER); }
export function scaled(n: number): number { return n * LIMIT - HALF; }
