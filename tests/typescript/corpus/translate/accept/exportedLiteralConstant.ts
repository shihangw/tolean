export const MAX_ITEMS = 10;

export function clamp(n: number): number {
  return n > MAX_ITEMS ? MAX_ITEMS : n;
}
