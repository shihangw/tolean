// expect: 5:1 an error class whose fields name a type of this file must come before the file's functions and constants
// Thrown names Detail, so no function may come before the class.
export interface Detail { readonly sku: string; }
export function first(n: bigint): bigint { return n; }
export class ShipError extends Error { constructor(message: string, readonly detail: Detail) { super(message); } }
