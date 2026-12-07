// An imported error class keeps its own name.
import { ShipError as Failure } from "./errors.ts";

export function fail(): bigint {
  throw new Failure("no", "sku");
}
