// Two error classes: one exported where it is declared, and one exported
// by an export list.
export class ShipError extends Error {
  readonly sku: string;
  constructor(message: string, sku: string) {
    super(message);
    this.sku = sku;
  }
}

class StockError extends Error {
  readonly count: bigint;
  constructor(message: string, count: bigint) {
    super(message);
    this.count = count;
  }
}

export { StockError };
