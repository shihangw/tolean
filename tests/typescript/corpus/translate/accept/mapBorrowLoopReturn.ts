// A return in the final loop of a void map borrow ends the function.
function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>): void {
  m.delete(9n);
  for (const k of ks) {
    if (k === 0n) {
      return;
    }
    m.set(k, 1n);
  }
}
export function f(x: bigint): bigint {
  const m = new Map<bigint, bigint>();
  m.set(9n, 2n);
  const ks: ReadonlyArray<bigint> = [1n, x, 3n];
  fill(m, ks);
  return (m.get(1n) ?? 0n) + (m.get(3n) ?? 0n) * 10n + (m.get(9n) ?? 0n) * 100n;
}
