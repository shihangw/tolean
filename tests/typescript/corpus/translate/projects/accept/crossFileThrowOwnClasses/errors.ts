// The class that ship.ts throws.
export class ShipError extends Error {
  readonly sku: string;
  constructor(message: string, sku: string) {
    super(message);
    this.sku = sku;
  }
}
