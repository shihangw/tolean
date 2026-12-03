// expect: 3:10 the regular expression flag 'g' is supported only on a literal that is the direct argument of 'replace' or 'replaceAll'
export function f(s: string): boolean {
  return /(?:a)/g.test(s);
}
