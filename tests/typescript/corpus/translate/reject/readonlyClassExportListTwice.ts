// expect: 6:22 'Q' is in two export lists
class Point {
  readonly x: bigint;
  constructor(x: bigint) { this.x = x; }
}
export { Point as Q, Point as Q };
