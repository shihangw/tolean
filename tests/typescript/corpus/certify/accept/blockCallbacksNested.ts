// certify: required
export function nested(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<ReadonlyArray<bigint>> {
  return xs.map((x) => {
    const row = xs.filter((y) => {
      const limit = x + k;
      return y > limit;
    });
    return row.map((y) => {
      const product = x * y;
      return product + k;
    });
  });
}

export function branched(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    if (x < 0n) {
      const y = -x * k;
      return y;
    } else {
      const y = x + k;
      return y;
    }
  });
}

export function guarded(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    if (x < 0n) return 0n;
    return x * k;
  });
}
