// target: ES2017
// expect: 4:10 the target ES2017 does not have the regular expression flag 's' (added in ES2018)
export function f(s: string): boolean {
  return /(?:a.b)/s.test(s);
}
