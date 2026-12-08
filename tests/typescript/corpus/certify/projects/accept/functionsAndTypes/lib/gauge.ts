// An interface, a type alias, a constant and functions that other files use.
export interface Gauge {
  readonly level: bigint;
  readonly max: bigint;
}

export type Level = bigint;

export const STEP: bigint = 2n;

export function clamp(x: bigint, lo: bigint, hi: bigint): bigint {
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x;
}
