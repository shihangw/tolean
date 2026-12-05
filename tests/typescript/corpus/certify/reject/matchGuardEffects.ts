// expect: match-fed callback certificate refused: stored match-fed callback result before another callback
export function f(s: string): number {
  const m = s.match(/(?:a)/g);
  const saved = (m ?? []).filter(x => x !== undefined);
  return (m ?? []).some(x => x !== undefined) ? 1 : 2;
}
