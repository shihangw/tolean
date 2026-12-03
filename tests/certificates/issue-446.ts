// `every` on an array of tuples: Lean rejects the certificate (#446).
export function allPositive(entries: ReadonlyArray<[string, bigint]>): boolean {
  return entries.every(e => e[0] !== '' && e[1] > 0n);
}

export function allPositivePattern(entries: ReadonlyArray<[string, bigint]>): boolean {
  return entries.every(([k, v]) => k !== '' && v > 0n);
}
