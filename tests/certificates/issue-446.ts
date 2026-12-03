export function allPositive(entries: ReadonlyArray<[string, bigint]>): boolean {
  return entries.every(e => e[0] !== '' && e[1] > 0n);
}

export function allPositivePattern(entries: ReadonlyArray<[string, bigint]>): boolean {
  return entries.every(([k, v]) => k !== '' && v > 0n);
}

export function allNamed(rows: ReadonlyArray<[string, bigint, string]>): boolean {
  return rows.every(r => r[0] !== '' || (r[1] > 0n && r[2] === 'x'));
}

export function allFlagged(rows: ReadonlyArray<[string, bigint, boolean]>): boolean {
  return rows.every(r => r[0] !== '' || (r[1] > 0n && r[2]));
}

export function allOutside(xs: ReadonlyArray<bigint>): boolean {
  return xs.every(x => x > 5n || x < 0n);
}
