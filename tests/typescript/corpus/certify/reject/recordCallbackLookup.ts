// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
type Counts = Record<string, number>;

export function counts(r: Counts, keys: string[]): number[] {
  return keys.map(k => r[k] ?? 0);
}
