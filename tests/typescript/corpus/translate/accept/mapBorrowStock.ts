// The program of issue #334, with an if in place of its switch.
export interface Shelf {
  readonly kind: 'shelf';
  readonly id: string;
}
export interface Outside {
  readonly kind: 'outside';
}
export type Place = Shelf | Outside;

export interface Move {
  readonly from: Place;
  readonly to: Place;
  readonly count: bigint;
}

function post(stock: Map<string, bigint>, place: Place, delta: bigint): void {
  if (place.kind === 'shelf') {
    stock.set(place.id, (stock.get(place.id) ?? 0n) + delta);
  }
}

export function apply(stock: Map<string, bigint>, move: Move): void {
  post(stock, move.from, -move.count);
  post(stock, move.to, move.count);
}

export function applyAll(moves: ReadonlyArray<Move>): Map<string, bigint> {
  const stock = new Map<string, bigint>();
  for (const move of moves) {
    apply(stock, move);
  }
  return stock;
}
