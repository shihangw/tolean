// certify: required
export function earlyFind(s: string): number {
  const v = (s.match(/(?:ab)/g) ?? []).map(x => x ?? "").find(x => {
    if (x === "") return false;
    return x.length > 1;
  });
  return (v ?? "").length;
}

export function coalesceBlockFind(s: string): number {
  const v = (s.match(/(?:(a)?b)/gu) ?? []).map(x => {
    return x ?? "";
  }).find(x => {
    if (x === "") return false;
    const n = x.length + 1;
    return n > 1;
  });
  return (v ?? "").length;
}

export function optionalEvery(m: ReadonlyArray<string | undefined> | null): boolean {
  return (m ?? []).filter(x => x !== undefined)
    .every(x => (x ?? "").length > 1);
}
