function putAll(m: Map<string, bigint>, ks: ReadonlyArray<string>): void {
  for (const k of ks) {
    m.set(k, 1n);
  }
}
export function f(ks: ReadonlyArray<string>): bigint {
  const m = new Map<string, bigint>();
  putAll(m, ks);
  return m.has("a") ? 1n : 0n;
}
