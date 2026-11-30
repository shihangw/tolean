// expect: 7:5 @tolean must be in a JSDoc comment
// A quote in a regular expression literal must not hide a misplaced
// annotation from the check.
export function unquote(s: string): string {
  return s.replace(/(?:')/, '');
}
/** @tolean trusted */
export function f(k: string): string {
  return k;
}
