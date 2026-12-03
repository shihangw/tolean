// certify: required
type Counts = Record<string, number>;
type Prices = Record<string, number | undefined>;

// A guard around a callback covers the reads of the same record and key in
// the callback. The callback lemma takes the guard as a premise, and the
// function's proof gives it from the branch.
export function shift(r: Counts, k: string, xs: number[]): number[] {
  if (Object.hasOwn(r, k)) {
    return xs.map((x) => (r[k] ?? 0) + x);
  }
  return xs;
}

export function above(r: Counts, k: string, xs: number[]): number[] {
  if (!Object.hasOwn(r, k)) return [];
  return xs.filter((x) => x > (r[k] ?? 0));
}

export function anyUnset(r: Prices, k: string, xs: number[]): boolean {
  const has = Object.hasOwn(r, k);
  if (has) {
    return xs.some((x) => r[k] === undefined || x === 0);
  }
  return false;
}
