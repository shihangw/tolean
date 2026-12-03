const COUNT = 21;
const BIG = 3n;
const BIGGER = BIG * BIG - 1n + 2n;
const BIG_BITS = (BIG & 1n) | (BIG ^ 6n) | (BIG << 2n) | (BIG >> 1n);
const BIG_NEG = -BIG;
const NAME = "tier";
const LABEL = NAME + "-" + COUNT + "-" + BIG + "-" + true;

export function label(): string { return LABEL; }
export function bigints(): bigint { return BIGGER + BIG_NEG + BIG_BITS; }
