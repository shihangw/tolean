// expect: 7:7 assign
type Counts = Record<string, number>;
export function f(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      r[k] = x;
      sum += r[k] ?? 0;
    }
  }
  return sum;
}
