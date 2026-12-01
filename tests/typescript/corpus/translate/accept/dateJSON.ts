/**
 * `JSON.stringify` writes a valid date as the text of `toISOString` in
 * quotes and an invalid date as `null` (Date.prototype.toJSON).
 */
export function json(t: number): string {
  const d = new Date(t);
  return JSON.stringify(d);
}

export function jsonPair(a: number, b: number): string {
  const ds: Date[] = [new Date(a), new Date(b)];
  return JSON.stringify(ds);
}
