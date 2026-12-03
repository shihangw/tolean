// The flags m, s and i on test, and g on the pattern of replace and replaceAll.
export function lastLine(s: string): boolean {
  return /(?:^b$)/m.test(s);
}

export function acrossLines(s: string): boolean {
  return /(?:a.b)/s.test(s);
}

export function word(s: string): boolean {
  return /(?:^[a-c]+x$)/i.test(s);
}

export function everyRun(s: string): string {
  return s.replace(/(?:a*)/g, "[$&]");
}

export function everyB(s: string): string {
  return s.replaceAll(/(?:b)/gi, "x");
}
