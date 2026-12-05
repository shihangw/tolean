// expect: match-fed callback certificate refused: nested callback on a match-fed path
export function f(s: string, rows: ReadonlyArray<string | undefined>, limit: number): number {
  const m = s.match(/(?:a)/g);
  const xs = m !== null && limit > 0 ? m : rows;
  return (xs ?? rows).map(x => rows.filter(y => y !== undefined).length).length;
}
