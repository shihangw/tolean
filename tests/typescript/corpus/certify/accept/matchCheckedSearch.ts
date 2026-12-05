// certify: required
export function first(s: string): boolean {
  const r = s.match(/(?:ab)/g);
  return ((r ?? []).map(x => x ?? "").find(x => x.length > 1) ?? "") !== "";
}

export function last(s: string): boolean {
  const r = s.match(/(?:ab)/g);
  return r === null ? false :
    (r.map(x => x ?? "").findLast(x => x.length > 1) ?? "") !== "";
}
