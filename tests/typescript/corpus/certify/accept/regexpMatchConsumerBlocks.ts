// certify: required
export function blockMapped(s: string): number {
  return (s.match(/(?:(a)?b)/g) ?? []).map(x => {
    const y = x ?? "";
    return y.length + 1;
  }).reduce((a, b) => {
    return a + b;
  }, 0);
}

export function blockFiltered(s: string): number {
  const m = s.match(/(?:(a)?b)/);
  return m === null ? 0 : m.filter(x => {
    return x !== undefined;
  }).length;
}
