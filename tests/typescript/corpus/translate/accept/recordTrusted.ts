// certify: required
/** @tolean trusted */
export type Counts = Readonly<Record<string, number>>;

export function countOf(counts: Counts, key: string): number {
  return counts[key] ?? 0;
}

export function maybeCount(key: string, counts?: Counts): number {
  return counts?.[key] ?? 0;
}

export function present(counts: Counts, key: string): boolean {
  return counts[key] !== undefined;
}

export function owns(counts: Counts, key: string): boolean {
  return Object.hasOwn(counts, key);
}

export function countsOf(counts: Counts, keys: string[]): number[] {
  return keys.map(k => counts[k] ?? 0);
}

export function total(counts: Counts, keys: string[]): number {
  let sum = 0;
  for (const key of keys) {
    sum += counts[key] ?? 0;
  }
  return sum;
}
