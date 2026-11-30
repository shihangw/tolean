// expect: 3:18 a Date has no method 'toISOString' in the subset
export function f(d: Date): string {
  return "at " + d.toISOString();
}
