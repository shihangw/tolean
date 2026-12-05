// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property
type Counts = Record<string, number>;
export function f(record: Counts, k: string, xs: number[]): number {
  let r = record;
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      r = {};
      sum += (r[k] ?? 0) + x;
    }
  }
  return sum;
}
