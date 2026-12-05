// certify: required
export function indexed(s: string): boolean {
  const r = s.match(/(?:ab)/g);
  if (r !== null) {
    return r.findIndex(x => { const y = (x ?? "").length > 1; return y; }) >= 0;
  }
  return false;
}

export function some(s: string): boolean {
  const r = s.match(/(?:ab)/g);
  return (r ?? []).some(x => {
    if ((x ?? "") === "") return false;
    return (x ?? "").length > 1;
  });
}
