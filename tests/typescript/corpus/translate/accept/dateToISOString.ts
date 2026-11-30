export function iso(t: number): string {
  const d = new Date(t);
  return d.toISOString();
}

export function isoYear(t: number): string {
  const d = new Date(t);
  const text = d.toISOString();
  return text.slice(0, 7);
}
