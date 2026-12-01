export interface Circle {
  readonly kind: 'circle';
  readonly r: number;
}
export interface Square {
  readonly kind: 'square';
  readonly side: number;
}
export interface Point {
  readonly kind: 'point';
}
export type Shape = Circle | Square | Point;

export function corners(s: Shape): number {
  let n = 0;
  switch (s.kind) {
    case 'circle':
    case 'point':
      n = 0;
      break;
    case 'square':
      n = 4;
      break;
  }
  return n;
}
