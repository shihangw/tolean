// certify: required
function choose(m: ReadonlyArray<string | undefined> | null,
  rows: ReadonlyArray<ReadonlyArray<number>>): ReadonlyArray<ReadonlyArray<number>> {
  if (m === null) return rows;
  return rows;
}

export function f(s: string, rows: ReadonlyArray<ReadonlyArray<number>>): number {
  const xs = choose(s.match(/(?:a)/g), rows);
  return xs.map(row => row.filter(x => x > 0).length).length;
}
