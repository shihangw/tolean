// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, or guard the read with Object.hasOwn(record, key)
type Counts = Record<string, number>;
export function rebound(r: Counts, key: string): number {
  let k = key;
  const has = Object.hasOwn(r, k);
  k = k + "x";
  if (has) {
    return r[k] ?? 0;
  }
  return 0;
}
