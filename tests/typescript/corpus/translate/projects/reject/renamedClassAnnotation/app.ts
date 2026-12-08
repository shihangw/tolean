import { Spot } from "./barrel.ts";
export function make(a: bigint): bigint {
  const p: Spot = new Spot(a, a);
  return p.x;
}
