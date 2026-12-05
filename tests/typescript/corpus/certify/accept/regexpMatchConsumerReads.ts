// certify: required
export function counted(s: string): number {
  const xs = s.match(/(?:a)/gy) ?? [];
  return xs.length;
}

export function indexed(s: string, i: number): string {
  const xs = s.match(/(?:(a)|(b))/) ?? [];
  return xs[i] ?? "none";
}

export function ternaryIndexed(s: string, i: number): string {
  const m = s.match(/(?:(\d+)-(\d+)?)/);
  return m === null ? "none" : m[i] ?? "missing";
}
