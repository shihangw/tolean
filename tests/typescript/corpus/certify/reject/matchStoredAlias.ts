// expect: stored match-fed callback result before another callback
export function alias(s: string): string {
  const r = s.match(/(?:ab)/g);
  const firstAlias = r;
  const secondAlias = firstAlias ?? [];
  const mapped = secondAlias.map(x => x ?? "");
  return mapped.find(x => x === "ab") ?? "";
}
