// expect: 3:10 toISOString needs a date
export function f(s: string): string {
  return s.toISOString();
}
