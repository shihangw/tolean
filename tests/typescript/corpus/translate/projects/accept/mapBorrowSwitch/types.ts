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
