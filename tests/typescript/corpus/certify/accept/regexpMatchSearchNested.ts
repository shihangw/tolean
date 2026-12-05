// certify: required
export function nestedFind(s: string): string {
  return (s.match(/(?:a)/g) ?? [])
    .map(x => ((x ?? "").match(/(?:a)/) ?? [])
      .map(y => y ?? "").find(y => y === "a") ?? "")
    .find(x => x === "a") ?? "";
}

export function nestedFindLast(s: string): string {
  return (s.match(/(?:a)/g) ?? [])
    .map(x => ((x ?? "").match(/(?:a)/) ?? [])
      .map(y => y ?? "").findLast(y => y === "a") ?? "")
    .findLast(x => x === "a") ?? "";
}

export function nestedControl(
  m: ReadonlyArray<ReadonlyArray<string | undefined> | null> | null
): string {
  return (m ?? []).map(xs => (xs ?? []).map(x => x ?? "")
    .findLast(x => x === "a") ?? "").findLast(x => x === "a") ?? "";
}
