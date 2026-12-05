// expect: 3:86 unsupported type
// The type of an error field must be declared before the class.
export class ShipError extends Error { constructor(message: string, readonly detail: Detail) { super(message); } }
export interface Detail { readonly sku: string; }
