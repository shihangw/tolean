// Calls a function of another file that can throw.
import { divide } from "./divide.ts";

export function half(a: number): number {
  return divide(a, 2);
}
