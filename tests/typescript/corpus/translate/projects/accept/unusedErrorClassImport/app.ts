// The code never names ShipError, so the import gives this file no Thrown,
// and it may call a function of another file that can throw.
import { ShipError } from "./errors.ts";
import { check } from "./lib.ts";

export function twice(n: bigint): bigint {
  const r = check(n);
  return r * 2n;
}
