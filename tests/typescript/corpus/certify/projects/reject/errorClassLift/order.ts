// Calls a function that throws an error class of its own file, so the call
// lifts that file's errors into this file's.
import { take } from "./stock.ts";

export function order(count: number): number {
  return take(count, 1);
}
