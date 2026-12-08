// expect: 7:10 'helper' is exported twice: a declaration of this file exports it too
class Point {
  readonly x: bigint;
  constructor(x: bigint) { this.x = x; }
}
export function helper(a: bigint): bigint { return a + 1n; }
export { Point as helper };
