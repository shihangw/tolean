// expect: nested callback on a match-fed path
function helper(m: ReadonlyArray<string | undefined> | null): boolean {
  return (m ?? []).every(x => (x ?? "").length > 1);
}
export function indirect(s: string, m: ReadonlyArray<string | undefined> | null): boolean {
  return (s.match(/(?:ab)/g) ?? []).map(x => helper(m) ? (x ?? "") : "")
    .some(x => x.length > 1);
}
