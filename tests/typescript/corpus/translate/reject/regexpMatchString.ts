// expect: 3:10 'match' takes one regular expression
export function f(s: string): Array<string | undefined> | null {
  return s.match("a");
}
