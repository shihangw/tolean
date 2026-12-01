export interface Shelf {
  readonly kind: 'shelf';
  readonly id: string;
}
export interface Outside {
  readonly kind: 'outside';
}
export type Place = Shelf | Outside;

function post(stock: Map<string, bigint>, place: Place, delta: bigint): void {
  switch (place.kind) {
    case 'shelf':
      stock.set(place.id, (stock.get(place.id) ?? 0n) + delta);
      return;
    case 'outside':
      return;
    default: {
      const unhandled: never = place;
      throw new Error('unhandled place');
    }
  }
}

export function applyAll(places: ReadonlyArray<Place>): Map<string, bigint> {
  const stock = new Map<string, bigint>();
  for (const place of places) {
    post(stock, place, 1n);
  }
  return stock;
}
