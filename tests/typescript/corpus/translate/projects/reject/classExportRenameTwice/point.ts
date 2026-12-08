export class Point {
  readonly x: bigint;
  constructor(x: bigint) { this.x = x; }
}
export function helper(a: bigint): bigint { return a + 1n; }
export { Point as helper };
