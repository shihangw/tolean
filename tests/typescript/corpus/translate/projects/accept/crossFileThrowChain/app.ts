// Throws StockError itself and lets the one of order pass. Both are one
// case of Thrown, because they are one class.
import { StockError } from './errors.ts';
import { order } from './order.ts';

export function checkout(count: bigint): bigint {
  if (count < 0n) {
    throw new StockError('negative count', count);
  }
  return order(count);
}
