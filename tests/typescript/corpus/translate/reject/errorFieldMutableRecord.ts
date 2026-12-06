// expect: 4:69 an error field must have a type that no alias can change
// A mutable Record could change after the throw, so it is refused.
export type Names = Record<string, string>;
export class ShipError extends Error { constructor(message: string, readonly names: Names) { super(message); } }
