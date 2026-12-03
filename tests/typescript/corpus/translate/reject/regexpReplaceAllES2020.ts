// target: ES2020
// expect: 4:10 the target ES2020 does not have String.prototype.replaceAll (added in ES2021)
export function f(s: string): string {
  return s.replaceAll(/(?:a)/g, "x");
}
