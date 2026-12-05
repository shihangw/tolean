// expect: nested callback on a match-fed path
export function nestedFindLast(s: string): string {
  return (s.match(/(?:a)/g) ?? [])
    .map(x => ((x ?? "").match(/(?:a)/) ?? [])
      .map(y => y ?? "").findLast(y => y === "a") ?? "")
    .findLast(x => x === "a") ?? "";
}
