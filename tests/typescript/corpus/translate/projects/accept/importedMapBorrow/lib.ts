export function put(m: Map<string, bigint>, k: string): void {
  m.set(k, 1n);
}

export function bump(m: Map<string, bigint>, k: string): bigint {
  const n = (m.get(k) ?? 0n) + 1n;
  m.set(k, n);
  return n;
}
