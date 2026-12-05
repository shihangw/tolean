// expect: match-fed certificate outside the checked grammar
export function looped(s: string): number {
  let n = 0;
  for (const x of s.match(/(?:a)/g) ?? []) {
    n += (x ?? "").length;
  }
  return n;
}
