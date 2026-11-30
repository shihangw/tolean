// certify: required
type Counts = Record<string, number>;
type Prices = Record<string, number | undefined>;

// No name of Object.prototype starts with "item:", so these reads need no
// guard: each finds an own property or undefined.
export function count(r: Counts, id: string): number {
  return r[`item:${id}`] ?? 0;
}

export function plus(r: Counts, id: string): number {
  return r["item:" + id] ?? 0;
}

export function nested(r: Prices, id: string, n: number): number {
  return r[`item:${id}:${n}`] ?? -1;
}

export function each(r: Counts, ids: string[]): number[] {
  return ids.map((id) => r[`item:${id}`] ?? 0);
}

export function total(r: Counts, ids: string[]): number {
  let sum = 0;
  for (const id of ids) {
    sum += r[`item:${id}`] ?? 0;
  }
  return sum;
}
