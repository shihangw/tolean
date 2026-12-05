// certify: required
export function nullableControl(m: ReadonlyArray<string | undefined> | null): string {
  return m === null ? "" :
    m.map(x => x ?? "").find(x => x === "a") ?? "";
}

export function arrayControl(m: ReadonlyArray<string | undefined>): string {
  return m.map(x => x ?? "").find(x => x === "a") ?? "";
}
