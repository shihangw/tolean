// An error field whose type is a readonly interface. The argument is an
// object literal or a value of the interface, which is also an ordinary
// parameter. A nested interface field and an alias of the interface work too.
export interface Count {
  readonly value: bigint;
}

export interface Detail {
  readonly sku: string;
  readonly count: Count;
}

export type Shown = Detail;

export class ShipError extends Error {
  readonly detail: Shown;
  constructor(message: string, detail: Shown) {
    super(message);
    this.detail = detail;
  }
}

export function ship(d: Detail, count: bigint): bigint {
  if (count < 0n) {
    throw new ShipError('negative count', { sku: d.sku, count: { value: count } });
  }
  if (count > d.count.value) {
    throw new ShipError('too many', d);
  }
  return d.count.value - count;
}
