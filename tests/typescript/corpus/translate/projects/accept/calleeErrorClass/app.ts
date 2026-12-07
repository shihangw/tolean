// A function of another file throws an error class of its file. This file
// lifts each error of that file into its own Thrown.
import { checked } from "./lib.ts";

export function twice(n: bigint): bigint {
  const k = checked(n);
  return k * 2n;
}
