export interface Tier { readonly name: string; readonly limit: number; }
const BASE = 10;
export const DEFAULT: Tier = { name: 'small', limit: BASE };
export const DEFAULT_TIERS: ReadonlyArray<Tier> = [DEFAULT, { name: 'large', limit: BASE * 10 }];
const SIZES = [1, 2, 3] as const;
const PAIR: readonly [number, string] = [BASE, 'x'];
const ALIAS = DEFAULT_TIERS;

export function defaultLimit(): number { return DEFAULT.limit; }
export function total(): number {
  let sum = 0;
  for (const t of ALIAS) { sum = sum + t.limit; }
  return sum + SIZES.length + PAIR[0];
}
export function names(): string { return DEFAULT.name + PAIR[1]; }
