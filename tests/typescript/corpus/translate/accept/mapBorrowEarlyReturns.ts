// Early returns in a void map borrow, with updates before them.
function put(m: Map<bigint, bigint>, x: bigint): void {
  if (m.has(x)) {
    m.delete(x);
    return;
  }
  m.set(x, 1n);
  if (x > 5n) {
    return;
  }
  m.set(0n, x);
}
export function f(x: bigint): bigint {
  const m = new Map<bigint, bigint>();
  m.set(3n, 9n);
  put(m, x);
  return (m.get(0n) ?? 7n) * 100n + (m.get(x) ?? 8n) * 10n + (m.get(3n) ?? 6n);
}
