// A Readonly<Record<string, V>> built from an object literal wherever the
// type is expected: an interface field, an array element, a map value, a
// tuple element, an argument, a return written inline or through an alias,
// and an annotated constant.
export type Value = string | number;
export type Detail = Readonly<Record<string, Value | null>>;
export type Names = Readonly<Record<string, string>>;

export interface Box {
  readonly code: string;
  readonly detail: Detail;
  readonly all: ReadonlyArray<Names>;
  readonly byKey: ReadonlyMap<string, Names>;
}

function size(names: Names): number {
  return Object.keys(names).length;
}

export function box(sku: string, n: number): Box {
  return {
    code: sku,
    detail: { sku: sku, n: n, carrier: null },
    all: [{ a: sku }, {}],
    byKey: new Map([['k', { b: sku }]]),
  };
}

export function inline(s: string): Readonly<Record<string, string>> {
  return { a: s, b: 'x' };
}

export function named(s: string): Names {
  const names: Names = { b: s, a: 'x' };
  return names;
}

export function pair(s: string): readonly [Names, number] {
  return [{ a: s }, size({ a: s, b: s })];
}
