// expect: 4:69 a plain parameter of an error class must be a bigint, a number, a boolean, a string or a literal union of strings
// Only a readonly field may hold an object.
export interface Detail { readonly sku: string; }
export class ShipError extends Error { constructor(message: string, detail: Detail) { super(message + detail.sku); } }
