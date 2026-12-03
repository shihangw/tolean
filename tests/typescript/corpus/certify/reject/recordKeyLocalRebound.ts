// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
type Counts = Record<string, number>;
// The key changes after the binding, so it is no longer safe.
export function f(r: Counts, id: string): number {
  let key = `item:${id}`;
  key = id;
  return r[key] ?? 0;
}
