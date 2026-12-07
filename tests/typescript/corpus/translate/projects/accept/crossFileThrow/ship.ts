// This file throws an error class that it imports.
import { ShipError } from './errors.ts';

export function ship(sku: string, count: bigint): bigint {
  if (count < 0n) {
    throw new ShipError('negative count', sku);
  }
  return count;
}
