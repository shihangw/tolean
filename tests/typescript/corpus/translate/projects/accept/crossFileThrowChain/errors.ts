// The class that the chain throws, declared at its end.
export class StockError extends Error {
  readonly count: bigint;
  constructor(message: string, count: bigint) {
    super(message);
    this.count = count;
  }
}
