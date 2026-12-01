import type { Move } from "./types.ts";
import { apply } from "./post.ts";

export function applyAll(moves: ReadonlyArray<Move>): Map<string, bigint> {
  const stock = new Map<string, bigint>();
  for (const move of moves) {
    apply(stock, move);
  }
  return stock;
}
