// The error classes of the project, declared once.
export class ShipError extends Error {
  readonly sku: string;
  constructor(message: string, sku: string) {
    super(message);
    this.sku = sku;
  }
}
