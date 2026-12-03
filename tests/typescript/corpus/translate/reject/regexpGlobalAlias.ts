// expect: 3:13 the regular expression flag 'g' is supported only on a literal that is the direct argument of 'replace' or 'replaceAll'
export function f(s: string): string {
  const r = /(?:a)/g;
  return s.replace(r, "x");
}
