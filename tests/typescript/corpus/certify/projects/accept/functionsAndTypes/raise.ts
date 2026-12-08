// Calls a function of another file, reads its constant and builds its interface.
import { clamp, STEP, type Gauge, type Level } from "./lib/gauge.ts";

export function raise(g: Gauge, step: Level): Gauge {
  return { level: clamp(g.level + step * STEP, 0n, g.max), max: g.max };
}

export function full(g: Gauge): boolean {
  return raise(g, 0n).level === g.max;
}
