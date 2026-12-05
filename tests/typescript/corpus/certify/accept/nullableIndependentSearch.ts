// certify: required
export function independent(
  m: ReadonlyArray<string | undefined> | null,
  n: ReadonlyArray<string | undefined> | null,
): string {
  const a = (m ?? []).map(x => x ?? "").find(x => x === "a") ?? "";
  return (n ?? []).map(x => x ?? "").find(x => x === "a") ?? "";
}
