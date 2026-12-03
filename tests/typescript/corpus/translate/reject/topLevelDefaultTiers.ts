// expect: 3:51 a top-level const initializer must be a primitive literal
interface Tier { name: string; limit: number; }
export const DEFAULT_TIERS: ReadonlyArray<Tier> = [{ name: 'small', limit: 10 }];
export function count(): number { return DEFAULT_TIERS.length; }
