// certify: required
// Arrays whose elements are `T | undefined`, read with `[i]` and `?.[i]`:
// the read flattens the two layers of `undefined`, so a read of a read is
// one `T | undefined`.
export function inner(xs: ReadonlyArray<ReadonlyArray<string | undefined> | undefined>, i: number, j: number): string | undefined {
  return xs[i]?.[j];
}

export function literal(xs: ReadonlyArray<ReadonlyArray<string | undefined> | undefined>): string | undefined {
  return xs[0]?.[1];
}

export function plain(xs: ReadonlyArray<number | undefined>, i: number): number {
  return xs[i] ?? -1;
}

export function optional(i: number, xs?: ReadonlyArray<number | undefined>): number | undefined {
  return xs?.[i];
}

export function deep(xs: ReadonlyArray<ReadonlyArray<ReadonlyArray<bigint | undefined> | undefined> | undefined>, i: number): bigint {
  return xs[i]?.[0]?.[i] ?? 0n;
}
