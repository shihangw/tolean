// certify: required
export function scaled(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    const y = x * k;
    return y + 1n;
  });
}
