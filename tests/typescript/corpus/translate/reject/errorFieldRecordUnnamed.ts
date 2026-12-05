// expect: 4:86 a Record type needs a name
// The Record row of issue 483, written inline, still needs a named type first.
export type Key = 'sku' | 'count';
export class ShipError extends Error { constructor(message: string, readonly detail: Readonly<Record<Key, string>>) { super(message); } }
