// certify: required
export function nestedEarly(
  m: ReadonlyArray<string | undefined> | null,
  inner: ReadonlyArray<string | undefined> | null,
  needle: string,
): string {
  return (m ?? []).map(x => {
    const z = x ?? "";
    if (z === "") return "";
    return (inner ?? []).map(y => {
      const unit = y ?? "";
      if (unit === "") return "";
      return unit;
    }).find(y => {
      if (y === "") return false;
      if (y === needle) return true;
      return false;
    }) ?? "";
  }).findLast(x => {
    if (x === "") return false;
    return x === needle;
  }) ?? "";
}
