// certify: required
export function nestedLoops<T>(
  xs: ReadonlyArray<bigint | undefined>,
  ys: ReadonlyArray<bigint>,
  value: T | null,
): bigint {
  let n = 0n;
  for (const x of xs) {
    if (x !== undefined) {
      n += x;
      for (const y of ys) {
        if (value === null) n += y;
      }
    }
  }
  return n;
}

export function nestedLoopsPlain(
  xs: ReadonlyArray<bigint>,
  ys: ReadonlyArray<bigint>,
): bigint {
  let n = 0n;
  for (const x of xs) {
    n += x;
    for (const y of ys) n += y;
  }
  return n;
}
