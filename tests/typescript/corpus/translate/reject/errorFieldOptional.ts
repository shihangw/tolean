// expect: 4:69 an error field of an object type must be a named interface of this file whose fields are readonly, required
// An optional field of the stored object is refused.
export interface Detail { readonly sku: string; readonly count?: bigint; }
export class ShipError extends Error { constructor(message: string, readonly detail: Detail) { super(message); } }
