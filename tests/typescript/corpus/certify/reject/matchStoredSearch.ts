// expect: stored match-fed callback result before another callback
export function stored(s: string): string {
  const xs = (s.match(/(?:a)/g) ?? []).map(x => x ?? "");
  const a = xs.find(x => x === "a") ?? "";
  return xs.find(x => x === a) ?? "";
}
