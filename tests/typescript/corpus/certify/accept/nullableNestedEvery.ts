// certify: required
export function nestedEvery(
  m: ReadonlyArray<string | undefined> | null,
  inner: ReadonlyArray<string | undefined> | null,
  n: number,
): boolean {
  return (m ?? []).map(x => x ?? "").filter(x => {
    const ys = (inner ?? []).map(y => y ?? "");
    return ys.every(y => {
      if (y === "") return false;
      return y.length <= n;
    });
  }).some(x => x.length > n);
}
