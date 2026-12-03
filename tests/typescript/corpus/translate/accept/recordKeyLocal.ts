// certify: required
type Counts = Record<string, number>;
type Prices = Record<string, number | undefined>;

// A local bound once to a key with a safe prefix is a safe key too. The
// certificate inlines the binding, so the read needs no guard.
export function count(r: Counts, id: string): number {
  const key = `item:${id}`;
  return r[key] ?? 0;
}

export function scaled(r: Prices, id: string, n: number): number {
  const key = "item:" + id;
  const scale = n * 2;
  return (r[key] ?? 1) * scale;
}

// A literal key that names no property of Object.prototype finds an own
// property or undefined, so it needs no guard either.
export function apples(r: Counts): number {
  return r["apple"] ?? 0;
}

export function shortKey(r: Prices): number {
  return r["to"] ?? -1;
}
