// certify: required
export function returnThenTwoLoops(
  xs: ReadonlyArray<bigint | undefined>,
  ys: ReadonlyArray<bigint>,
): bigint {
  for (const x of xs) {
    if (x === undefined) return 0n;
  }
  let n = 0n;
  for (const y of ys) n += y;
  for (const z of ys) n += z;
  return n;
}

export function returnNullThenLoop(
  xs: ReadonlyArray<bigint | null>,
  ys: ReadonlyArray<bigint>,
): bigint {
  for (const x of xs) {
    if (x === null) return 0n;
  }
  let n = 0n;
  for (const y of ys) n += y;
  return n;
}
