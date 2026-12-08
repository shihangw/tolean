import { total } from "./total.ts";

export function mean(xs: number[]): number {
  return total(xs) / xs.length;
}
