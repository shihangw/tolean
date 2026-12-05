// certify: required
export function captures(s: string): Array<string | undefined> | null {
  return s.match(/(?:(\d+)-(\d+)?)/);
}

export function every(s: string): Array<string | undefined> | null {
  return s.match(/(?:a+)/g);
}

export function never(s: string): Array<string | undefined> | null {
  return s.match(/(?:x(?:))/y);
}

export function size(m: Array<string | undefined> | null): number {
  if (m === null) return -1;
  return m.length;
}
