// expect: 3:10 the regular expression flags 'u' and 'i' together are not supported, because case folding with 'u' follows the Unicode version of the engine
export function f(s: string): boolean {
  return /(?:a)/iu.test(s);
}
