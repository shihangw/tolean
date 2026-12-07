// An error class with the same name as the one in count.ts.
export class ValidationError extends Error {
  readonly sku: string;
  constructor(message: string, sku: string) {
    super(message);
    this.sku = sku;
  }
}
