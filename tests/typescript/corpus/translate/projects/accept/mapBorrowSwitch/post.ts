import type { Place, Move } from "./types.ts";

export function post(stock: Map<string, bigint>, place: Place, delta: bigint): void {
  switch (place.kind) {
    case 'shelf':
      stock.set(place.id, (stock.get(place.id) ?? 0n) + delta);
      return;
    case 'outside':
      return;
  }
}

export function apply(stock: Map<string, bigint>, move: Move): void {
  post(stock, move.from, -move.count);
  post(stock, move.to, move.count);
}
