// This file throws its own error class and two that it imports. Each error
// keeps the class that declares it, whichever file throws it.
import { ShipError } from "./errors.ts";
import { StockError } from "./barrel.ts";

class LabelError extends Error {}

export function ship(sku: string, count: bigint): bigint {
  if (count < 0n) {
    throw new ShipError("negative count", sku);
  }
  if (count > 100n) {
    throw new StockError(`too many: ${count}`, count);
  }
  if (sku === "") {
    throw new LabelError("empty sku");
  }
  return count;
}
