// The classes of point.ts, imported directly, through a re-export and under
// another name. Each construction calls the constructor of point.ts, and each
// method call calls its method.
import { Point, Tally } from "./barrel.ts";
import { Spot } from "./barrel.ts";
import { Point as Pair } from "./point.ts";

export function total(a: bigint, b: bigint): bigint {
  const p: Point = new Point(a, b);
  const s = new Spot(b, a);
  const q = new Pair(a, 1n);
  return p.sum() + s.sum() + q.x + p.y;
}

export function describe(a: bigint): string {
  return new Point(a, a + 1n).label();
}

export function count(n: number, step: number): number {
  const t = new Tally(n);
  return t.next(step) + t.start;
}

export function origin(): Point {
  return new Point(0n, 0n);
}
