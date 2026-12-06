// An error field whose type is a Readonly<Record<string, V>>, where V is a
// union with null. The throw builds the record from object literals, with
// different keys for each code. The record keeps its own keys in insertion
// order, so a caller outside the file can list them with Object.entries.
export type Value = string | number | bigint;
export type Detail = Readonly<Record<string, Value | null>>;
export type Code = 'negative_count' | 'late_order';

export class ShipError extends Error {
  readonly code: Code;
  readonly detail: Detail;
  constructor(code: Code, message: string, detail: Detail) {
    super(message);
    this.code = code;
    this.detail = detail;
  }
}

export function ship(sku: string, count: bigint, atMs: number, cutoffMs: number): bigint {
  if (count < 0n) {
    throw new ShipError('negative_count', 'negative count', { sku: sku, count: count });
  }
  if (atMs > cutoffMs) {
    throw new ShipError('late_order', 'order after cutoff', { atMs, cutoffMs, carrier: null });
  }
  return count;
}
