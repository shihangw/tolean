// The other class named ValidationError.
export class ValidationError extends Error {
  readonly count: bigint;
  constructor(message: string, count: bigint) {
    super(message);
    this.count = count;
  }
}

export function checkCount(count: bigint): bigint {
  if (count < 1n) {
    throw new ValidationError('count below one', count);
  }
  return count;
}
