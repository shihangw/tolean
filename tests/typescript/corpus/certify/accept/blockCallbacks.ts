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

export function reassigned(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    let y = x;
    y = y * k;
    y += 1n;
    return y;
  });
}

export function assignedIf(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    let y = x;
    if (x < 0n) y = 0n;
    return y * k;
  });
}

export function assignedBoth(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    let y = x;
    if (x < 0n) {
      y = 0n;
      y += k;
    } else {
      y *= k;
      y -= 1n;
    }
    return y;
  });
}

export function nestedAssignments(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    let y = x;
    if (x < 0n) {
      if (k > 0n) y = -y;
      else y = k;
    }
    return y;
  });
}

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
