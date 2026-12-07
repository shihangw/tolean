// This file declares a class named ShipError and imports the ShipError of
// errors.ts under two other names. The two imports share one case of
// Thrown, and the file's own class keeps its own case.
import { ShipError as RemoteShipError } from "./errors.ts";
import { Failure } from "./barrel.ts";

class ShipError extends Error {}

export function ship(sku: string, count: bigint): bigint {
  if (count < 0n) {
    throw new RemoteShipError("negative count", sku);
  }
  if (count > 100n) {
    throw new Failure(`too many: ${count}`, sku);
  }
  if (sku === "") {
    throw new ShipError("empty sku");
  }
  return count;
}
