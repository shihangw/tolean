// expect: match-fed certificate outside the checked grammar
function matches(s: string): Array<string | undefined> | null {
  return s.match(/(?:ab)/g);
}
export function indirect(s: string): boolean {
  return (matches(s) ?? []).some(x => (x ?? "").length > 1);
}
