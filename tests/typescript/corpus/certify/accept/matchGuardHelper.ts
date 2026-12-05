// certify: required
function passRows(rows: ReadonlyArray<ReadonlyArray<number>>): ReadonlyArray<ReadonlyArray<number>> {
  return rows;
}

export function f(s: string, rows: ReadonlyArray<ReadonlyArray<number>>): number {
  const m = s.match(/(?:a)/g);
  let xs = rows;
  if (m !== null) { xs = passRows(rows); } else { xs = passRows(rows); }
  return xs.map(row => row.filter(x => x > 0).length).length;
}
