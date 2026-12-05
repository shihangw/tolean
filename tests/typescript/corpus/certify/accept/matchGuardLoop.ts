// certify: required
export function f(s: string, rows: ReadonlyArray<string | undefined>): number {
  const m = s.match(/(?:a)/g);
  let xs = rows;
  for (const item of (m === null ? rows : rows)) {
    if (m === null) break;
    xs = rows;
  }
  return xs.map(x => rows.filter(y => y !== undefined).length).length;
}
