// expect: 6:24 a callback may not change captured variables
type Counts = Record<string, number>;
export function f(r: Counts, key: string, xs: number[]): number[] {
  let k = key;
  if (Object.hasOwn(r, k)) {
    return xs.map(x => {
      k = "toString";
      return (r[k] ?? 0) + x;
    });
  }
  return [];
}
