// expect: 3:10 invalid hexadecimal regular expression escape
export function f(s: string): boolean {
  return /(?:\u{41})/.test(s);
}
