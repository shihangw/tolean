// expect: 3:69 an error field may not be a Record yet
// A Record with string keys stays refused; see issue 484.
export class ShipError extends Error { constructor(message: string, readonly detail: Readonly<Record<string, string>>) { super(message); } }
