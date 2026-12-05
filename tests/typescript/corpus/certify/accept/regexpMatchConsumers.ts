// certify: required
// Callbacks must reduce in both the null branch and the match branch.
export function mapped(s: string): number {
  return (s.match(/(?:a)/g) ?? []).map(x => x ?? "").length;
}

export function filtered(s: string): number {
  const m = s.match(/(?:(a)?b)/);
  return m === null ? 0 : m.filter(x => x !== undefined).length;
}

export function folded(s: string): number {
  const m = s.match(/(?:(a)?b)/g);
  return m !== null ? m.map(x => x ?? "").reduce((a, b) => a + b.length, 0) : -1;
}

export function reduced(s: string): number {
  return (s.match(/(?:(a)?b)/u) ?? []).map(x => x === undefined ? 0 : x.length).reduce((a, b) => a + b, 0);
}
