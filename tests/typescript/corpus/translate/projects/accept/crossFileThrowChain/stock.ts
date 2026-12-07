// Throws the class of errors.ts.
import { StockError } from './errors.ts';

export function take(count: bigint): bigint {
  if (count > 10n) {
    throw new StockError('out of stock', count);
  }
  return 10n - count;
}
