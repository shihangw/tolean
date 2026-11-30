// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, or guard the read with Object.hasOwn(record, key)
type Counts = Record<string, number>;
export function f(r: Counts, id: string): number {
  return r[`${id}:item`] ?? 0;
}
