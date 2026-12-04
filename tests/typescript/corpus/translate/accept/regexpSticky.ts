// The flags g and y on a literal receiver of test, and y on the pattern of
// replace and replaceAll.
export function anyA(s: string): boolean {
  return /(?:a)/g.test(s);
}

export function startsWithA(s: string): boolean {
  return /(?:a)/y.test(s);
}

export function firstRun(s: string): string {
  return s.replace(/(?:a+)/y, "<$&>");
}

export function leadingRuns(s: string): string {
  return s.replace(/(?:a|b)/gy, "x");
}

export function leadingAll(s: string): string {
  return s.replaceAll(/(?:a?)/giy, "[$&]");
}
