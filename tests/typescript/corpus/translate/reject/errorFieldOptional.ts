// expect: 4:69 an error field must have a type that no alias can change
// An optional field of the stored object is refused.
export interface Detail { readonly sku: string; readonly count?: bigint; }
export class ShipError extends Error { constructor(message: string, readonly detail: Detail) { super(message); } }
