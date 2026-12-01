import { put, bump as inc } from "./lib.ts";
import { store } from "./relay.ts";

export function f(k: string): bigint {
  const m = new Map<string, bigint>();
  put(m, k);
  store(m, k + "!");
  const n = inc(m, k);
  return n + (m.get(k) ?? 0n) + (m.get(k + "!") ?? 0n);
}
