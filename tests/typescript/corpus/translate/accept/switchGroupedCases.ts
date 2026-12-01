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

export function hasArea(s: Shape): boolean {
  switch (s.kind) {
    case 'circle':
    case 'square':
      return true;
    case 'point':
      return false;
  }
}
