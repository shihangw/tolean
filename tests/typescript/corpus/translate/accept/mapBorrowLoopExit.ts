// A loop in a map borrow may break and continue.
function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>): void {
  for (const k of ks) {
    if (k === 0n) {
      continue;
    }
    if (k > 5n) {
      break;
    }
    m.set(k, 1n);
  }
}
export function f(x: bigint): bigint {
  const m = new Map<bigint, bigint>();
  const ks: ReadonlyArray<bigint> = [0n, 1n, x, 3n];
  fill(m, ks);
  return (m.get(1n) ?? 0n) + (m.get(3n) ?? 0n) * 10n + (m.get(x) ?? 0n) * 100n;
}
