// expect: 3:13 the regular expression flags 'g' and 'y' are supported only on a literal that is the direct argument of 'replace', 'replaceAll' or 'match' or the direct receiver of 'test'
export function f(s: string): string {
  const r = /(?:a)/g;
  return s.replace(r, "x");
}
