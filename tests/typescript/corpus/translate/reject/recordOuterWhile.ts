// expect: 6:5 unsupported statement
type Counts = Record<string, number>;
export function f(r: Counts, k: string, n: number): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    while (n > 0) {
      sum += r[k] ?? 0;
      n--;
    }
  }
  return sum;
}
