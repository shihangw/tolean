// expect: 2:35 @tolean must be in a JSDoc comment
export function f(r: Readonly</** @tolean trusted */ Record<string, number>>, k: string): number {
  return r[k] ?? 0;
}
