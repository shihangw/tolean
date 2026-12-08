import { type Point } from "./point.ts";
export function make(a: bigint): bigint {
  const p = new Point(a, a);
  return p.x;
}
