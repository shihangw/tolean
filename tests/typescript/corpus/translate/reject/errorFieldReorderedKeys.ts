// expect: 6:105 write the fields in the order that Detail declares them
// An object literal argument must write the fields in declaration order, as
// any object literal of an interface must.
export interface Detail { readonly sku: string; readonly count: bigint; }
export class ShipError extends Error { constructor(message: string, readonly detail: Detail) { super(message); } }
export function ship(sku: string, count: bigint): bigint { if (count < 0n) { throw new ShipError('neg', { count: count, sku: sku }); } return count; }
