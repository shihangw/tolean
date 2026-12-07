// This file declares no error class. It calls a function of another file
// that throws one, so its Thrown gets a case for the class, and each call
// lifts the error of ship.ts into its own.
import { ship } from './ship.ts';

export function shipTwice(sku: string, count: bigint): bigint {
  const first = ship(sku, count);
  const second = ship(sku, first + 1n);
  return first + second;
}

export function shipOrFail(sku: string, count: bigint): bigint {
  if (sku === '') {
    throw new Error('empty sku');
  }
  return ship(sku, count);
}
