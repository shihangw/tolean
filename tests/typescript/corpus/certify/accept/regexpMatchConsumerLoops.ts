// certify: required
export function looped(s: string): number {
  let n = 0;
  for (const x of s.match(/(?:a)/g) ?? []) {
    if (x !== undefined) {
      n += x.length;
    }
  }
  return n;
}

export function guarded(s: string): number {
  const m = s.match(/(?:a+)/g);
  let n = 0;
  if (m !== null) {
    for (const x of m) {
      n += (x ?? "").length;
    }
  }
  return n;
}
