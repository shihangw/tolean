// Calls a function that calls a function of a third file.
import { twice, type Point } from "./middle.ts";

export function move(p: Point): Point {
  return twice(p, 1);
}

export function sum(p: Point): number {
  return move(p).x + p.y;
}
