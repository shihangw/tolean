import { Point } from "./point.ts";
export function make(a: bigint): bigint {
  return new Point(a, a).sum();
}
export { Point };
