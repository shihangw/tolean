// certify: required
function matchArray(s: string): Array<string | undefined> | null {
  return s.match(/(?:ab)/g);
}
export function indirect(s: string): boolean {
  return (matchArray(s) ?? []).some(x => (x ?? "").length > 1);
}
