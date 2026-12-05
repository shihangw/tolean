// certify: required
export function seedLength(m: ReadonlyArray<string | undefined> | null): number {
  const seed = m ?? [];
  return [1, 2].reduce((acc, item) => acc, seed).length;
}

export function seedSome(m: ReadonlyArray<string | undefined> | null): boolean {
  const seed = m ?? [];
  return [1, 2, 3].reduce((acc, item) => acc, seed).some(x => (x ?? "").length > 1);
}
