// A map borrow may change its map in a loop that may throw.
function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>, x: bigint): void {
  for (const k of ks) {
    if (k === 0n) {
      throw new Error("zero");
    }
    if (!m.has(k)) {
      m.set(k, x);
    }
  }
  m.delete(9n);
}
export function f(ks: ReadonlyArray<bigint>): bigint {
  const m = new Map<bigint, bigint>();
  m.set(9n, 1n);
  m.set(2n, 4n);
  fill(m, ks, 3n);
  return (m.has(9n) ? 100n : 0n) + (m.get(2n) ?? 0n) * 10n + (m.get(5n) ?? 0n);
}
