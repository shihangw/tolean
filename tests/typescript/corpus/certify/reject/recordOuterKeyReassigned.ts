// expect: an unguarded Record<string, V> read can find an inherited Object.prototype property
type Counts = Record<string, number>;
export function f(r: Counts, key: string, xs: number[]): number {
  let k = key;
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      sum += (r[k] ?? 0) + x;
      k = "toString";
    }
  }
  return sum;
}
