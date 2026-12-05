// certify: required
export function assigned(s: string, rows: ReadonlyArray<ReadonlyArray<number>>): number {
  const m = s.match(/(?:a)/g);
  let xs = rows;
  if (m === null) { xs = rows; } else { xs = rows; }
  return xs.map(row => row.filter(x => x > 0).length).length;
}

export function conditional(s: string, rows: ReadonlyArray<ReadonlyArray<number>>,
  limit: number): number {
  const m = s.match(/(?:a)/g);
  const xs = m === null ? rows : (limit > 0 ? rows : rows);
  return xs.map(row => row.filter(x => x > limit).length).length;
}
