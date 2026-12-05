// certify: required
export function guardedPredicate(xs: ReadonlyArray<bigint>, k: bigint): boolean {
  return xs.some((x) => {
    if (x < 0n) return false;
    let y = x;
    if (k < 0n) y = -y;
    return y > k;
  });
}

export function indexed(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<number> {
  return xs.map((x, i) => {
    if (x < k) return -i;
    const position = i + 1;
    return position;
  });
}

export function foundIndex(xs: ReadonlyArray<bigint>, k: bigint): number {
  return xs.findIndex((x) => {
    let keep = x > k;
    if (x < 0n) keep = false;
    return keep;
  });
}

export function foundLast(xs: ReadonlyArray<bigint>, k: bigint): bigint {
  return xs.findLast((x) => {
    if (x < 0n) return false;
    else return x > k;
  }) ?? -99n;
}
