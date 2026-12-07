// No annotation may name an error class, so an import with `type` has no use.
import { type ShipError } from "./errors.ts";

export function count(): bigint {
  return 1n;
}
