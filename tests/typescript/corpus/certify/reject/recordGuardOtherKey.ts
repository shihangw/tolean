// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, or guard the read with Object.hasOwn(record, key)
type Counts = Record<string, number>;
export function other(r: Counts, key: string, k2: string): number {
  if (!Object.hasOwn(r, key)) {
    return 0;
  }
  return r[k2] ?? 0;
}
