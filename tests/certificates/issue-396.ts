type R = Record<string, number>;
export function f(r: R, ids: string[]): number {
  return ids.reduce((acc, id) => acc + (r[`item:${id}`] ?? 0), 0);
}
