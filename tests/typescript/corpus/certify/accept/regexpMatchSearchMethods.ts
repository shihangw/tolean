// certify: required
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
