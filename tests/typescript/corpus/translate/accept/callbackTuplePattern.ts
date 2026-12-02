// A callback of `map`, `filter`, `find`, `some` or `every` may take an array
// pattern on an array of tuples. Each named element becomes a `let` of a
// projection of the parameter.
export function labels(entries: ReadonlyArray<[string, bigint]>): ReadonlyArray<bigint> {
  return entries.map(([k, v]) => k.length > 0 ? v : -v);
}

export function large(entries: ReadonlyArray<[string, bigint]>, limit: bigint): ReadonlyArray<[string, bigint]> {
  return entries.filter(([, v]) => v > limit);
}

export function valueOf(entries: ReadonlyArray<[string, bigint]>, key: string): bigint {
  return entries.find(([k]) => k === key)?.[1] ?? 0n;
}

export function anyNamed(entries: ReadonlyArray<[string, bigint, boolean]>, key: string): boolean {
  return entries.some(([k, , on]) => on && k === key);
}

export function allPositive(entries: ReadonlyArray<[string, bigint]>): boolean {
  return entries.every(([k, v]) => k !== '' && v > 0n);
}
