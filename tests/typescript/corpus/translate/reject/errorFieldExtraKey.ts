// expect: 6:62 'extra' is not a field of Detail
// An object literal argument may not have a key that the interface lacks.
export interface Detail { readonly sku: string; }
export class ShipError extends Error { constructor(message: string, readonly detail: Detail) { super(message); } }
export function ship(sku: string): string {
  if (sku === '') { throw new ShipError('empty', { sku: sku, extra: 1n }); }
  return sku;
}
