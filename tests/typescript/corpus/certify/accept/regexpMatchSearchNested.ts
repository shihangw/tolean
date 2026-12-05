// certify: required
export function nestedControl(
  m: ReadonlyArray<ReadonlyArray<string | undefined> | null> | null
): string {
  return (m ?? []).map(xs => (xs ?? []).map(x => x ?? "")
    .findLast(x => x === "a") ?? "").findLast(x => x === "a") ?? "";
}
