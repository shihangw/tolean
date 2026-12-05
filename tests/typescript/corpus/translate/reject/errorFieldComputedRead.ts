// expect: 6:58 may be indexed
// A computed key may not read a value of an interface: an object literal
// inherits from Object.prototype, so a key such as 'toString' would not read a field.
export type Key = 'sku' | 'name';
export interface Detail { readonly sku: string; readonly name: string; }
export function read(d: Detail, k: Key): string { return d[k]; }
