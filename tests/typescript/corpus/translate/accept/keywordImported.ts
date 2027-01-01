// Names that Lean reads as keywords only after some imports, and names with
// `$`. The output of a recursive function has such an import.
export interface Item {
  readonly price: bigint;
  readonly rest: Item | null;
}

export function total(reprove: Item): bigint {
  const rest = reprove.rest;
  if (rest === null) return reprove.price;
  return reprove.price + total(rest);
}

export function throwError($: bigint, by$: bigint): bigint {
  const test_extern = $ + by$;
  return test_extern;
}
