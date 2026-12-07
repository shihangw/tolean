// Two files declare a class named ValidationError. This file throws both,
// so it imports one of them under another name. Each has its own case of
// Thrown.
import { ValidationError } from "./address.ts";
import { ValidationError as CountError } from "./count.ts";

export function ship(sku: string, count: bigint): bigint {
  if (sku === "") {
    throw new ValidationError("empty sku", sku);
  }
  if (count < 0n) {
    throw new CountError("negative count", count);
  }
  return count;
}
