import { double } from "./base.js";

export function quadruple(n: number): number {
  return double(double(n));
}
