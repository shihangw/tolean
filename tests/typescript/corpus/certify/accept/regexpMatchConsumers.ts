// certify: required
// A `match` result whose `null` case falls back to an empty array through
// `??`, or is tested in a ternary or an `if` guard, then fed to `map`,
// `filter`, `reduce`, `for...of`, `length` and indexing. Each consumer must
// reduce in the `null` branch as well as in the match branch.
export function mapped(s: string): number {
  return (s.match(/(?:a)/g) ?? []).map(x => x ?? "").length;
}

export function filtered(s: string): number {
  const m = s.match(/(?:(a)?b)/);
  return m === null ? 0 : m.filter(x => x !== undefined).length;
}

export function folded(s: string): number {
  const m = s.match(/(?:(a)?b)/g);
  return m !== null ? m.map(x => x ?? "").reduce((a, b) => a + b.length, 0) : -1;
}

export function reduced(s: string): number {
  return (s.match(/(?:(a)?b)/u) ?? []).map(x => x === undefined ? 0 : x.length).reduce((a, b) => a + b, 0);
}

export function looped(s: string): number {
  let n = 0;
  for (const x of s.match(/(?:a)/g) ?? []) {
    if (x !== undefined) {
      n += x.length;
    }
  }
  return n;
}

export function guarded(s: string): number {
  const m = s.match(/(?:a+)/g);
  let n = 0;
  if (m !== null) {
    for (const x of m) {
      n += (x ?? "").length;
    }
  }
  return n;
}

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

export function blockMapped(s: string): number {
  return (s.match(/(?:(a)?b)/g) ?? []).map(x => {
    const y = x ?? "";
    return y.length + 1;
  }).reduce((a, b) => {
    return a + b;
  }, 0);
}

export function blockFiltered(s: string): number {
  const m = s.match(/(?:(a)?b)/);
  return m === null ? 0 : m.filter(x => {
    return x !== undefined;
  }).length;
}
