// expect: 2:5 @tolean must be in a JSDoc comment
/** @tolean trusted */
export function f(k: string): string {
  return k;
}
