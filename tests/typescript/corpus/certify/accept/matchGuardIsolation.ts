// certify: required
export function f(
  s: string,
  rows: ReadonlyArray<ReadonlyArray<number>>
): number {
  const m = s.match(/(?:a)/g);
  const xs = m === null ? rows : rows;
  return xs.map(row => row.filter(x => x > 0).length).length;
}
