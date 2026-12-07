// An error class with the same name as the one in address.ts.
export class ValidationError extends Error {
  readonly count: bigint;
  constructor(message: string, count: bigint) {
    super(message);
    this.count = count;
  }
}
