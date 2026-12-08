// The bottom of a chain of imports.
export interface Point {
  x: number;
  y: number;
}

export function shift(p: Point, d: number): Point {
  return { x: p.x + d, y: p.y };
}
