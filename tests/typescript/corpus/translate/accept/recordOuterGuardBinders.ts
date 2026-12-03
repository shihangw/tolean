// certify: required
type Counts = Record<string, number>;

// An outer guard covers the callback's reads when the callback also binds
// an index or destructures a tuple, because neither binder is r or k.
export function withIndex(r: Counts, k: string, xs: number[]): number[] {
  if (Object.hasOwn(r, k)) {
    return xs.map((x, i) => (r[k] ?? 0) + x + i);
  }
  return xs;
}

export function pairs(r: Counts, k: string, xs: [number, number][]): number[] {
  if (Object.hasOwn(r, k)) {
    return xs.map(([x, y]) => (r[k] ?? 0) + x + y);
  }
  return [];
}
