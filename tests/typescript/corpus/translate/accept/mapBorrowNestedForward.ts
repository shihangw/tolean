// Calls inside branches and loops forward a borrowed map.
function put(m: Map<string, bigint>, k: string, x: bigint): void {
  m.set(k, x);
}
function fill(m: Map<string, bigint>, ks: ReadonlyArray<string>, x: bigint): void {
  if (x > 0n) {
    put(m, "a", x);
  } else {
    m.delete("b");
  }
  for (const k of ks) {
    put(m, k, x);
  }
}
export function f(x: bigint): bigint {
  const m = new Map<string, bigint>();
  m.set("b", 5n);
  const ks: ReadonlyArray<string> = ["c", "d"];
  fill(m, ks, x);
  return (m.get("a") ?? 0n) * 1000n + (m.get("b") ?? 0n) * 100n + (m.get("c") ?? 0n) + (m.get("d") ?? 0n);
}
