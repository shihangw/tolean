// One of two classes named ValidationError.
export class ValidationError extends Error {
  readonly field: string;
  constructor(message: string, field: string) {
    super(message);
    this.field = field;
  }
}

export function checkAddress(street: string): string {
  if (street === '') {
    throw new ValidationError('empty street', 'street');
  }
  return street;
}
