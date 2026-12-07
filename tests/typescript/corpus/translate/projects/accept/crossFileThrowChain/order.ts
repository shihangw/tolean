// Calls take, so its Thrown has the case of errors.ts's StockError, though
// this file never names the class.
import { take } from './stock.ts';

export function order(count: bigint): bigint {
  const left = take(count);
  return left;
}
