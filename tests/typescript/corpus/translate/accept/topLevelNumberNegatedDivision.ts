const HALF = -(6 / 2);
const NEG_ZERO = -(0 / 1);
const NEG_ZERO_DIVIDEND = -0 / 5;
const NEG_INFINITY = -(1 / 0);
const NOT_A_NUMBER = -(0 / 0);
const CHOSEN = HALF < 0 ? -(7 / 2) : 7 / 2;

export function half(): number { return HALF; }
export function negZero(): number { return NEG_ZERO; }
export function negZeroIsZero(): boolean { return NEG_ZERO === 0; }
export function negZeroInverse(): number { return 1 / NEG_ZERO; }
export function negZeroDividend(): number { return 1 / NEG_ZERO_DIVIDEND; }
export function negInfinity(): number { return NEG_INFINITY; }
export function notANumber(): number { return NOT_A_NUMBER; }
export function chosen(): number { return CHOSEN; }
