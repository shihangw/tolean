const MAX_ITEMS = 10;
export const MIN_ITEMS: number = -10;
const BIG: bigint = -123456789012345678901234567890n;
const LABEL: string = "limit\uD83D\uDE00";
const FLAG: boolean = true;
const NOTHING: null = null;
const NEGATIVE_ZERO = -0;
const N = 2;

export function clamp(n: number): number {
  return n > MAX_ITEMS ? MAX_ITEMS : n;
}

export function minimum(): number { return MIN_ITEMS; }
export function big(): bigint { return BIG; }
export function label(): string { return LABEL; }
export function flag(): boolean { return FLAG; }
export function nothing(): null { return NOTHING; }
export function negativeZero(): number { return NEGATIVE_ZERO; }
export function numberModelShadow(): number { return N; }
export function parameterShadow(MAX_ITEMS: number): number { return MAX_ITEMS; }

export function localShadow(): number {
  const MAX_ITEMS = 3;
  return MAX_ITEMS;
}

export function later(): bigint { return LATER; }
const LATER = 99n;
