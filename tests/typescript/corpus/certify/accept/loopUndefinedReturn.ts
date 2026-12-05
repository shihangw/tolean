// certify: required
export function indexOfUndef(xs: ReadonlyArray<bigint | undefined>): bigint {
  let i = 0n;
  for (const x of xs) {
    if (x === undefined) return i;
    i += 1n;
  }
  return -1n;
}

export function indexOfNull(xs: ReadonlyArray<bigint | null>): bigint {
  let i = 0n;
  for (const x of xs) {
    if (x === null) return i;
    i += 1n;
  }
  return -1n;
}

export function returnWithTwoLocals(xs: ReadonlyArray<bigint | undefined>): bigint {
  let i = 0n;
  let n = 0n;
  for (const x of xs) {
    if (x === undefined) return i + n;
    i += 1n;
    n += x;
  }
  return -1n;
}
