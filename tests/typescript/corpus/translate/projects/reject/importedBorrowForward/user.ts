import { put } from "./lib.ts";
function fwd(m: Map<string, bigint>, k: string): void {
  put(m, k);
}
export function f(k: string): bigint {
  const m = new Map<string, bigint>();
  fwd(m, k);
  return m.get(k) ?? 0n;
}
