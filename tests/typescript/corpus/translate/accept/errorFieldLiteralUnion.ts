// An error field whose type is a literal union of strings, named directly
// or through an alias, as a parameter property or a separate declaration.
export type Reason = 'negative' | 'too_large';
export type Why = Reason;

export class CheckError extends Error {
  readonly why: Why;
  constructor(message: string, readonly reason: Reason, why: Why) {
    super(message);
    this.why = why;
  }
}

export function check(n: bigint, why: Why): bigint {
  if (n < 0n) {
    throw new CheckError('negative', 'negative', why);
  }
  if (n > 100n) {
    throw new CheckError('too large', 'too_large', 'too_large');
  }
  return n;
}
