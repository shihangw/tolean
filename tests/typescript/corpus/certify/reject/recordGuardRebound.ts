// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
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
