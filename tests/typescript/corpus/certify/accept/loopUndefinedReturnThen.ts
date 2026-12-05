// certify: required
export function returnThenLoopPlain(
  xs: ReadonlyArray<bigint>,
  ys: ReadonlyArray<bigint>,
): bigint {
  for (const x of xs) {
    if (x === 0n) return 0n;
  }
  let n = 0n;
  for (const y of ys) n += y;
  return n;
}

export function returnThenSecondLoop(
  xs: ReadonlyArray<bigint>,
  ys: ReadonlyArray<bigint>,
): bigint {
  for (const x of xs) {
    if (x === 0n) return 0n;
  }
  let n = 0n;
  for (const y of ys) n += y;
  for (const z of ys) n += z;
  return n;
}

export function returnThenLoop(
  xs: ReadonlyArray<bigint | undefined>,
  ys: ReadonlyArray<bigint>,
): bigint {
  for (const x of xs) {
    if (x === undefined) return 0n;
  }
  let n = 0n;
  for (const y of ys) n += y;
  return n;
}
