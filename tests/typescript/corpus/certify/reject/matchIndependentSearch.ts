// expect: stored match-fed callback result before another callback
export function independent(s: string, t: string): string {
  const a = (s.match(/(?:a)/g) ?? []).map(x => x ?? "").find(x => x === "a") ?? "";
  return (t.match(/(?:a)/g) ?? []).map(x => x ?? "").find(x => x === "a") ?? "";
}
