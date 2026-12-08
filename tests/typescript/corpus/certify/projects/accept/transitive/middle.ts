// Calls the file below it and re-exports its interface.
import { shift, type Point } from "./base.ts";
export type { Point } from "./base.ts";

export function twice(p: Point, d: number): Point {
  return shift(shift(p, d), d);
}
