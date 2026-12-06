// expect: 7:50 an object literal must build an interface
// An object literal inherits Object.prototype, so it cannot build a trusted Record.
/** @tolean trusted */
export type Names = Readonly<Record<string, string>>;
export class ShipError extends Error { constructor(message: string, readonly names: Names) { super(message); } }
export function ship(sku: string): string {
  if (sku === '') { throw new ShipError('empty', { a: sku }); }
  return sku;
}
