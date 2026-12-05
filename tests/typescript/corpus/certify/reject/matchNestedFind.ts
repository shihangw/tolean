// expect: nested callback on a match-fed path
export function nestedFind(s: string): string {
  return (s.match(/(?:a)/g) ?? [])
    .map(x => ((x ?? "").match(/(?:a)/) ?? [])
      .map(y => y ?? "").find(y => y === "a") ?? "")
    .find(x => x === "a") ?? "";
}
