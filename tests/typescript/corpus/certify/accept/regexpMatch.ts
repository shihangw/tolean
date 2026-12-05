// certify: required
// `match` results: a non-global match with captures, a global match, the
// null result, and reads of the elements by index, by `?.[i]` and by
// iteration.
export function captures(s: string): Array<string | undefined> | null {
  return s.match(/(?:(\d+)-(\d+)?)/);
}

export function every(s: string): Array<string | undefined> | null {
  return s.match(/(?:a+)/g);
}

export function never(s: string): Array<string | undefined> | null {
  return s.match(/(?:x(?:))/y);
}

export function found(s: string): boolean {
  return s.match(/(?:a)/) !== null;
}

export function second(s: string): string {
  const m = s.match(/(?:(\d+)-(\d+)?)/);
  if (m === null) {
    return "none";
  }
  return m[2] ?? "missing";
}

export function nth(s: string, i: number): string | undefined {
  return s.match(/(?:(a)|(b))/)?.[i];
}

export function first(s: string): string | undefined {
  return s.match(/(?:(a)|(b))/)?.[1];
}

export function count(s: string): number {
  const m = s.match(/(?:a)/gu) ?? [];
  return m.length;
}

export function missing(s: string): number {
  const m = s.match(/(?:(x)?(y)?z)/);
  let n = 0;
  if (m !== null) {
    for (const part of m) {
      if (part === undefined) {
        n = n + 1;
      }
    }
  }
  return n;
}

export function size(m: Array<string | undefined> | null): number {
  if (m === null) {
    return -1;
  }
  return m.length;
}

// A match result stored in an interface field: its codec is the nullable
// array of optional strings.
interface Box {
  readonly values: Array<string | undefined> | null;
}

export function boxed(s: string): Box {
  return { values: s.match(/(?:(a)?b)/u) };
}

export function unboxed(box: Box, i: number): string {
  return box.values?.[i] ?? "none";
}
