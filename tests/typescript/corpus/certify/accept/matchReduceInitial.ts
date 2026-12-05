// certify: required
export function seedLength(s: string): number {
  const seed = s.match(/(?:ab)/g) ?? [];
  return [1, 2].reduce((acc, item) => acc, seed).length;
}

export function seedSome(s: string): boolean {
  const seed = s.match(/(?:ab)/g) ?? [];
  return [1, 2, 3].reduce((acc, item) => acc, seed).some(x => (x ?? "").length > 1);
}
