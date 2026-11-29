// A map borrow may throw, and may change its map in both branches of an if.
function put(m: Map<bigint, bigint>, x: bigint): void {
  if (x < 0n) {
    throw new Error("negative");
  }
  m.set(1n, x);
  if (m.has(2n)) {
    m.delete(2n);
  } else {
    m.set(2n, x);
  }
}
export function f(x: bigint): bigint {
  const m = new Map<bigint, bigint>();
  m.set(2n, 5n);
  put(m, x);
  put(m, x);
  return (m.get(1n) ?? 7n) + (m.get(2n) ?? 0n);
}
