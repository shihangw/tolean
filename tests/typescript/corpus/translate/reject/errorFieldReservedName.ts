// expect: 4:69 a parameter of an error class may not be named cause, which Error owns
// An object field may not take a name that Error owns.
export interface Detail { readonly sku: string; }
export class ShipError extends Error { constructor(message: string, readonly cause: Detail) { super(message); } }
