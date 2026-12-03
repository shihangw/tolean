// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
type Counts = Record<string, number>;
// A reduce callback does not carry a guard from outside it.
export function f(r: Counts, k: string, xs: number[]): number {
  if (Object.hasOwn(r, k)) {
    return xs.reduce((a, x) => a + (r[k] ?? 0) + x, 0);
  }
  return 0;
}
