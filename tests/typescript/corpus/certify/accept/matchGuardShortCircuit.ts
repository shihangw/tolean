// certify: required
export function conjunction(s: string, rows: ReadonlyArray<ReadonlyArray<number>>,
  limit: number): number {
  const m = s.match(/(?:a)/g);
  const xs = m !== null && limit > 0 ? rows : rows;
  return xs.map(row => row.filter(x => x > limit).length).length;
}

export function disjunction(s: string, rows: ReadonlyArray<ReadonlyArray<number>>,
  limit: number): number {
  const m = s.match(/(?:a)/g);
  const xs = m === null || limit > 0 ? rows : rows;
  return xs.map(row => row.filter(x => x > limit).length).length;
}
