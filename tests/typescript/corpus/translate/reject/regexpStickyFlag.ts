// expect: 3:10 the regular expression flag 'y' is not supported
export function f(s: string): boolean {
  return /(?:a)/y.test(s);
}
