// Another class named Length, in yards, which scales to feet.
export class Length {
  constructor(readonly value: number) {}
  scaled(): number {
    return this.value * 3;
  }
}
