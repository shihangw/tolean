// certify: required
export function inline(s: string, limit: number, needle: string): string {
  const m = s.match(/(?:ab)/g);
  return (m ?? []).map(x => x ?? "").filter(x => x.length > limit)
    .findLast(x => x.startsWith(needle)) ?? "";
}
