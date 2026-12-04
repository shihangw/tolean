const VOWELS: ReadonlySet<string> = new Set(["a", "e"]);

export function isVowel(c: string): boolean {
  return VOWELS.has(c);
}

export function count(): number {
  return VOWELS.size;
}
