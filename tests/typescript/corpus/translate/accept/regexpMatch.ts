// certificate-refusal: match-fed certificate outside the checked grammar
// `match` gives null or an array whose elements are `string | undefined`:
// a capture that does not take part is undefined. With `g` it gives every
// match. An element is read with `??`, by index or by iteration.
export function parts(s: string): Array<string | undefined> | null {
  return s.match(/(?:(\d+)-(\d+)?)/);
}

export function all(s: string): Array<string | undefined> | null {
  return s.match(/(?:a+)/g);
}

export function second(s: string): string {
  const m = s.match(/(?:(\d+)-(\d+)?)/);
  if (m === null) {
    return "none";
  }
  return m[2] ?? "missing";
}

export function first(s: string): string | undefined {
  return s.match(/(?:(a)|(b))/)?.[1];
}

export function count(s: string): number {
  const m = s.match(/(?:a)/gu) ?? [];
  return m.length;
}
