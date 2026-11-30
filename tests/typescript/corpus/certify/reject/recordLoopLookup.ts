// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
type Counts = Record<string, number>;

export function total(r: Counts, keys: string[]): number {
  let sum = 0;
  for (const key of keys) {
    sum += r[key] ?? 0;
  }
  return sum;
}
