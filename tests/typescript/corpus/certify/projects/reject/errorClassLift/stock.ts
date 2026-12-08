// A file with an error class and a function that throws it.
export class OutOfStock extends Error {
  constructor() {
    super("out of stock");
    this.name = "OutOfStock";
  }
}

export function take(count: number, wanted: number): number {
  if (wanted > count) throw new OutOfStock();
  return count - wanted;
}
