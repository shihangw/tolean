// Calls functions of two files that each throw their own ValidationError.
// Each class keeps its own case of Thrown.
import { checkAddress } from './address.ts';
import { checkCount } from './count.ts';

export function label(street: string, count: bigint): string {
  const s = checkAddress(street);
  const c = checkCount(count);
  return `${c} to ${s}`;
}
