// expect: 3:10 with the regular expression flag 'u', '\-' is an escape only in a character class
export function f(s: string): boolean {
  return /(?:a\-b)/u.test(s);
}
