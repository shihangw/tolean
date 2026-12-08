import { Point } from "./point.ts";

export function total(a: bigint, b: bigint): bigint {
  const p = new Point(a, b);
  return p.sum();
}
