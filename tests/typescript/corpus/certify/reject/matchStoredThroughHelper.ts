// expect: stored match-fed callback result before another callback
function helper(m: ReadonlyArray<string | undefined> | null):
  ReadonlyArray<string | undefined> | null {
  const unused = (m ?? []).map(x => x ?? "").find(x => x === "ab") ?? "";
  return m;
}
export function indirect(s: string): boolean {
  return (helper(s.match(/(?:ab)/g)) ?? []).some(x => (x ?? "").length > 1);
}
