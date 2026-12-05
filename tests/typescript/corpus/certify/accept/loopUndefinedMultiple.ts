// certify: required
export function twoLoops(
  xs: ReadonlyArray<bigint | undefined>,
  ys: ReadonlyArray<bigint>,
): bigint {
  let n = 0n;
  for (const x of xs) {
    if (x !== undefined) n += x;
  }
  for (const y of ys) n += y;
  return n;
}

export function twoGeneric<T>(
  xs: ReadonlyArray<bigint>,
  ys: ReadonlyArray<bigint>,
  value: T | null,
): bigint {
  let n = 0n;
  for (const x of xs) {
    if (value === null) n += x;
  }
  for (const y of ys) {
    if (value !== null) n += y;
  }
  return n;
}

export function threeLoops(
  xs: ReadonlyArray<bigint | undefined>,
  ys: ReadonlyArray<bigint>,
  zs: ReadonlyArray<bigint>,
): bigint {
  let n = 0n;
  for (const x of xs) {
    if (x !== undefined) n += x;
  }
  for (const y of ys) n += y;
  for (const z of zs) n += z;
  return n;
}

export function mixedLoops<T>(
  xs: ReadonlyArray<bigint | undefined>,
  ys: ReadonlyArray<bigint>,
  zs: ReadonlyArray<bigint>,
  value: T | null,
): bigint {
  let n = 0n;
  for (const x of xs) {
    if (x !== undefined) n += x;
  }
  for (const y of ys) {
    if (value === null) n += y;
  }
  for (const z of zs) n += z;
  return n;
}
