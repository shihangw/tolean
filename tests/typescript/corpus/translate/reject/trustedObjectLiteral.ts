// expect: 6:26 an object literal must build an interface
/** @tolean trusted */
export type Counts = Record<string, number>;

export function f(): number {
  const counts: Counts = { a: 1 };
  return counts['a'] ?? 0;
}
