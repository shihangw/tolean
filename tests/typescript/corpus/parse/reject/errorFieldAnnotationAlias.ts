// expect: 6:3 each error field needs one required same-name parameter with the same type annotation
// The parser compares annotations as written, so an alias of the same type differs.
export type Reason = 'negative' | 'too_large';
export class CheckError extends Error {
  readonly reason: 'negative' | 'too_large';
  constructor(message: string, reason: Reason) {
    super(message);
    this.reason = reason;
  }
}
