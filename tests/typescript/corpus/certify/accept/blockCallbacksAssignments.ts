// certify: required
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
