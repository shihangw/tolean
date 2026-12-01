// expect: 3:3 a function that returns void must be a map borrow, which changes its Map parameters: a map borrow may hold only set, delete
function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>): void {
  for (const k of ks) {
    if (k === 0n) {
      return;
    }
    m.set(k, k);
  }
  m.set(0n, 1n);
}

export function f(ks: ReadonlyArray<bigint>): bigint {
  const m = new Map<bigint, bigint>();
  fill(m, ks);
  return m.get(0n) ?? 0n;
}
