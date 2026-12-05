// certify: required
export function accumulated(xs: ReadonlyArray<bigint>, k: bigint): bigint {
  return xs.reduce((acc, x) => {
    let total = acc;
    if (x < 0n) total -= x;
    else total += x;
    return total;
  }, k);
}

export function sortedCopy(xs: ReadonlyArray<bigint>, _k: bigint): ReadonlyArray<bigint> {
  return [...xs].sort((a, b) => {
    return a < b ? -1 : a > b ? 1 : 0;
  });
}

export function sortedNew(xs: ReadonlyArray<bigint>, _k: bigint): ReadonlyArray<bigint> {
  return xs.toSorted((a, b) => {
    return a < b ? -1 : a > b ? 1 : 0;
  });
}
