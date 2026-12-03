const LIMITS: ReadonlyMap<string, number> = new Map([["low", 1], ["high", 9]]);
const VOWELS: ReadonlySet<string> = new Set(["a", "e"]);

export function known(key: string): boolean {
  return LIMITS.has(key) && LIMITS.size > 1;
}

export function isVowel(c: string): boolean {
  return VOWELS.has(c);
}

export function total(): number {
  let n = 0;
  for (const [, v] of LIMITS) {
    n += v;
  }
  return n + VOWELS.size;
}
