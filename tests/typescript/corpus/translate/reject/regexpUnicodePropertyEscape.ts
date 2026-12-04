// expect: 3:10 Unicode property escapes '\p{…}' and '\P{…}' are not supported, because their sets follow the Unicode version of the engine
export function f(s: string): boolean {
  return /(?:\p{L})/u.test(s);
}
