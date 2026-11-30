// A borrow that returns a value may return early.
function bump(m: Map<string, bigint>, k: string, x: bigint): bigint {
  if (x < 0n) {
    m.delete(k);
    return 0n;
  }
  m.set(k, x);
  if (x > 10n) return 10n;
  m.set("z", 1n);
  return x + 1n;
}
export function f(x: bigint): bigint {
  const m = new Map<string, bigint>();
  m.set("a", 3n);
  const y = bump(m, "a", x);
  return y * 1000n + (m.get("a") ?? 0n) * 10n + (m.get("z") ?? 0n);
}
