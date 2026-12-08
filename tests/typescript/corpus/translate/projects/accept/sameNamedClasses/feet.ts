// A class named Length, in feet.
export class Length {
  constructor(readonly value: number) {}
  scaled(): number {
    return this.value;
  }
}
