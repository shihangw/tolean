// certify: required
type Counts = Record<string, number>;

interface Entry {
  id: string;
  count: number;
}

// Reads of a key with the safe prefix "item:" in a callee, in a reduce
// callback, and inside arrays, objects and call arguments.
function get(r: Counts, id: string): number {
  return r[`item:${id}`] ?? 0;
}

export function viaCall(r: Counts, id: string): number {
  return get(r, id);
}

export function viaTwoCalls(r: Counts, id: string): number {
  return viaCall(r, id) + get(r, id + "x");
}

export function sum(r: Counts, ids: string[]): number {
  return ids.reduce((acc, id) => acc + (r[`item:${id}`] ?? 0), 0);
}

export function sumViaCall(r: Counts, ids: string[]): number {
  return ids.reduce((acc, id) => acc + get(r, id), 0);
}

export function mapViaCall(r: Counts, ids: string[]): number[] {
  return ids.map((id) => get(r, id));
}

export function loopViaCall(r: Counts, ids: string[]): number {
  let total = 0;
  for (const id of ids) {
    total += get(r, id);
  }
  return total;
}

export function inArray(r: Counts, id: string): number[] {
  return [r[`item:${id}`] ?? 0];
}

export function inObject(r: Counts, id: string): Entry {
  return { id, count: r[`item:${id}`] ?? 0 };
}

function double(n: number): number {
  return n * 2;
}

export function inArgument(r: Counts, id: string): number {
  return double(r[`item:${id}`] ?? 0);
}
