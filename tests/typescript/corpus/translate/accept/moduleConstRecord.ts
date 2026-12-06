// Module constants whose type is a Readonly<Record<K, V>>, built from object
// literals: one with string keys, one with a literal union of keys. No alias
// can change such a value, so it counts as readonly here as it does for an
// error field, and a function can throw the string-keyed one as a detail.
export type Weights = Readonly<Record<string, number>>;
export type Size = 'small' | 'large';
export type Limits = Readonly<Record<Size, bigint>>;

export const WEIGHTS: Weights = { b: 1, a: 2 };
export const LIMITS: Limits = { small: 10n, large: 100n };
export const DETAIL: Weights = { zone: 3, attempt: 1 };

export class ShipError extends Error {
  readonly code: string;
  readonly detail: Weights;
  constructor(code: string, message: string, detail: Weights) {
    super(message);
    this.code = code;
    this.detail = detail;
  }
}

export function weightCount(): number {
  return Object.keys(WEIGHTS).length;
}

export function limit(size: Size): bigint {
  return LIMITS[size];
}

export function ship(count: bigint): bigint {
  if (count > LIMITS.large) {
    throw new ShipError('x', 'm', DETAIL);
  }
  return count;
}
