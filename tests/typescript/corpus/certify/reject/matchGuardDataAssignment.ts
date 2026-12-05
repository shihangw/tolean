// expect: match-fed callback certificate refused: nested callback on a match-fed path
export function f(s: string, rows: ReadonlyArray<string | undefined>): number {
  const m = s.match(/(?:a)/g);
  let xs = rows;
  if (m !== null) { xs = m; } else { xs = rows; }
  return xs.map(x => rows.filter(y => y !== undefined).length).length;
}
