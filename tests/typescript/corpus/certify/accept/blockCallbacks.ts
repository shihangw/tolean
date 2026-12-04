// certify: required
export function mapped(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    const y = x * k;
    return y + 1n;
  });
}

export function filtered(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.filter((x) => {
    const y: bigint = x * k;
    return y > 0n;
  });
}

export function somePositive(xs: ReadonlyArray<bigint>, k: bigint): boolean {
  return xs.some((x) => {
    const y = x * k;
    return y > 0n;
  });
}

export function everyPositive(xs: ReadonlyArray<bigint>, k: bigint): boolean {
  return xs.every((x) => {
    let y = x * k;
    return y > 0n;
  });
}

export function found(xs: ReadonlyArray<bigint>, k: bigint): bigint {
  return xs.find((x) => {
    const y = x * k;
    return y > 0n;
  }) ?? -99n;
}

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
