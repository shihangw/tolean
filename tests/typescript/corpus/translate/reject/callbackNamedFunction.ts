// expect: 6:20 'filter' needs an arrow callback
function positive(x: bigint): boolean {
  return x > 0n;
}
export function f(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  return xs.filter(positive);
}
