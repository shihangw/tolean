// certify: required
type Counts = Record<string, number>;

// A guard covers the reads in its branch, after other bindings.
export function enclosing(r: Counts, key: string, scale: number): number {
  if (Object.hasOwn(r, key)) {
    const base = scale * 2;
    const v = r[key] ?? 0;
    return v + base;
  }
  return 0;
}

// A negated guard that returns covers the rest of the function.
export function early(r: Counts, key: string): number {
  if (!Object.hasOwn(r, key)) {
    return 0;
  }
  return r[key] ?? 0;
}

// A local bound to a guard is a guard.
export function bound(r: Counts, key: string): number {
  const has = Object.hasOwn(r, key);
  if (has) {
    return r[key] ?? 0;
  }
  return 0;
}

// A guard in a reduce callback.
export function sum(r: Counts, keys: string[]): number {
  return keys.reduce((acc, k) => Object.hasOwn(r, k) ? acc + (r[k] ?? 0) : acc, 0);
}
