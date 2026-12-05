// expect: 5:69 an error field may not be a Record yet
// A Record with a literal-union key stays refused; see issue 484.
export type Key = 'sku' | 'count';
export type Fields = Readonly<Record<Key, string>>;
export class ShipError extends Error { constructor(message: string, readonly detail: Fields) { super(message); } }
