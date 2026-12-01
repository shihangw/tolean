type R = Record<string, number>;
function get(r: R, id: string): number {
  return r[`item:${id}`] ?? 0;
}
export function f(r: R, id: string): number {
  return get(r, id);
}
