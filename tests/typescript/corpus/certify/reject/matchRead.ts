// expect: match-fed certificate outside the checked grammar
export function indexed(s: string): string {
  const m = s.match(/(?:(a)?b)/);
  return m === null ? "" : m[1] ?? "";
}
