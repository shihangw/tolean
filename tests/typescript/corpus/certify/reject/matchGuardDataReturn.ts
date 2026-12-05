// expect: match-fed callback certificate refused: stored match-fed callback result before another callback
function choose(m: ReadonlyArray<string | undefined> | null,
  rows: ReadonlyArray<string | undefined>): ReadonlyArray<string | undefined> {
  if (m === null) return rows;
  return m;
}

export function f(s: string, rows: ReadonlyArray<string | undefined>): number {
  const xs = choose(s.match(/(?:a)/g), rows);
  const saved = xs.filter(x => x !== undefined);
  return rows.filter(x => x !== undefined).length;
}
