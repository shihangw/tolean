// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only
type Counts = Record<string, number>;
// The loop-step lemma does not carry a guard from outside the loop.
export function f(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      sum += (r[k] ?? 0) + x;
    }
  }
  return sum;
}
