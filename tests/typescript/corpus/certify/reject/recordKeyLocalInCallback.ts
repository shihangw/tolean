// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
type Counts = Record<string, number>;
// The callback lemma does not see the binding of key.
export function f(r: Counts, id: string, xs: number[]): number[] {
  const key = `item:${id}`;
  return xs.map((x) => (r[key] ?? 0) + x);
}
