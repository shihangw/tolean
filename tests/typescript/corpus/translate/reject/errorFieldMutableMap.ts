// expect: 3:69 an error field must have a type that no alias can change
// A Map could change after the throw, so only ReadonlyMap is accepted.
export class ShipError extends Error { constructor(message: string, readonly counts: Map<string, bigint>) { super(message); } }
