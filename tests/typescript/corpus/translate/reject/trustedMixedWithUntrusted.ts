// expect: 6:48 the argument does not have the parameter's type
/** @tolean trusted */
export type Counts = Record<string, number>;
type Plain = Record<string, number>;
export function f(c: Counts): number { return c['a'] ?? 0; }
export function g(p: Plain): number { return f(p); }
