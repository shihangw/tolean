// This file declares its own error class and calls functions of two other
// files: one throws ShipError, the other a plain Error.
import { ship } from './ship.ts';
import { parseCount } from './parse.ts';

class OrderError extends Error {
  readonly total: bigint;
  constructor(message: string, total: bigint) {
    super(message);
    this.total = total;
  }
}

export function place(sku: string, text: string): bigint {
  const count = parseCount(text);
  const shipped = ship(sku, count);
  if (shipped > 3n) {
    throw new OrderError('too many', shipped);
  }
  return shipped;
}
