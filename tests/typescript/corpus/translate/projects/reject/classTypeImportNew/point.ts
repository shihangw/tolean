// Two ordinary classes. Point is exported where it is declared, and Counter
// by an export list that renames it to Tally.
export class Point {
  readonly x: bigint;
  readonly y: bigint;
  constructor(x: bigint, y: bigint) {
    this.x = x;
    this.y = y;
  }
  sum(): bigint {
    return this.x + this.y;
  }
  label(): string {
    return `(${this.x}, ${this.y})`;
  }
}

class Counter {
  constructor(readonly start: number) {}
  next(step: number): number {
    return this.start + step;
  }
}

export { Counter as Tally };
