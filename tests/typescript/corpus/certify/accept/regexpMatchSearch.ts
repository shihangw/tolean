// certify: required
// Search results can appear only after a match result and its map reduce.
export function ternaryFind(s: string): string {
  const m = s.match(/(?:a)/u);
  return m === null ? "" :
    m.map(x => x ?? "").find(x => x === "a") ?? "";
}

export function guardedFind(s: string): string {
  const m = s.match(/(?:a)/u);
  if (m !== null) {
    return m.map(x => x ?? "").find(x => x === "a") ?? "";
  }
  return "";
}

export function fallbackFind(s: string): string {
  return (s.match(/(?:a)/u) ?? []).map(x => x ?? "")
    .find(x => x === "a") ?? "";
}

export function blockFind(s: string): string {
  const m = s.match(/(?:a)/u);
  return m === null ? "" : m.map(x => {
    return x ?? "";
  }).find(x => {
    return x === "a";
  }) ?? "";
}

export function mappedFindIndex(s: string): number {
  return (s.match(/(?:a)/u) ?? []).map(x => x ?? "")
    .findIndex(x => x === "a");
}

export function mappedFindLast(s: string): string {
  return (s.match(/(?:a)/u) ?? []).map(x => x ?? "")
    .findLast(x => x === "a") ?? "";
}

export function mappedSome(s: string): boolean {
  return (s.match(/(?:a)/u) ?? []).map(x => x ?? "")
    .some(x => x === "a");
}

export function mappedEvery(s: string): boolean {
  return (s.match(/(?:a)/u) ?? []).map(x => x ?? "")
    .every(x => x === "a");
}

export function mappedFilter(s: string): number {
  return (s.match(/(?:a)/u) ?? []).map(x => x ?? "")
    .filter(x => x === "a").length;
}

export function nullableControl(m: ReadonlyArray<string | undefined> | null): string {
  return m === null ? "" :
    m.map(x => x ?? "").find(x => x === "a") ?? "";
}

export function arrayControl(m: ReadonlyArray<string | undefined>): string {
  return m.map(x => x ?? "").find(x => x === "a") ?? "";
}
