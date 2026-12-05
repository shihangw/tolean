// expect: 3:69 an error field may not be a map yet
// A map stays refused; see issue 484.
export class ShipError extends Error { constructor(message: string, readonly detail: ReadonlyMap<string, string>) { super(message); } }
