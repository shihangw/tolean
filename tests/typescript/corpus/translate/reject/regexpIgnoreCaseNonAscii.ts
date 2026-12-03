// expect: 3:10 the regular expression flag 'i' needs a pattern of ASCII characters and classes; on other characters, case-insensitive matching follows the Unicode version of the engine
export function f(s: string): boolean {
  return /(?:é)/i.test(s);
}
