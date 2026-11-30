// certify: required
type Prices = Record<string, number | undefined>;

export function early(r: Prices, key: string): number {
  const has = Object.hasOwn(r, key);
  if (!has) {
    return -1;
  }
  const doubled = 2;
  return (r[key] ?? 0) * doubled;
}

export function total(r: Prices, keys: string[]): number {
  return keys.reduce((acc, k) => Object.hasOwn(r, k) ? acc + (r[k] ?? 0) : acc, 0);
}

export function loop(r: Prices, keys: string[]): number {
  let sum = 0;
  for (const k of keys) {
    if (!Object.hasOwn(r, k)) {
      continue;
    }
    sum += r[k] ?? 0;
  }
  return sum;
}
