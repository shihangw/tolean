const LIMITS: ReadonlyMap<string, number> = new Map([["low", 1], ["high", 9]]);

export function known(key: string): boolean {
  return LIMITS.has(key) && LIMITS.size > 1;
}

export function total(): number {
  let n = 0;
  for (const [, v] of LIMITS) {
    n += v;
  }
  return n;
}
