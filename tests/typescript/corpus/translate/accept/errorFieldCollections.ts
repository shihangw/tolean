// Error fields of every readonly composite type: a Record with a
// literal-union key, a ReadonlyMap, a ReadonlySet, a ReadonlyArray, a
// readonly tuple, and an interface whose fields are nullable and hold a
// Record. The throw builds each from the expression that the field type
// expects.
export type Key = 'sku' | 'count';
export type Fields = Readonly<Record<Key, string>>;
export type Names = Readonly<Record<string, string>>;
export type Label = string | bigint;

export interface Info {
  readonly note: Label | null;
  readonly names: Names;
}

export class StockError extends Error {
  constructor(
    message: string,
    readonly fields: Fields,
    readonly counts: ReadonlyMap<string, bigint>,
    readonly tags: ReadonlySet<string>,
    readonly sizes: ReadonlyArray<number>,
    readonly pair: readonly [string, bigint],
    readonly info: Info,
  ) {
    super(message);
  }
}

export function stock(sku: string, count: bigint, size: number): bigint {
  if (count < 0n) {
    throw new StockError(
      'negative',
      { sku: sku, count: 'negative' },
      new Map([[sku, count]]),
      new Set([sku, 'stock']),
      [size, 1],
      [sku, count],
      { note: null, names: { first: sku, second: 'two' } },
    );
  }
  return count;
}
