// expect: 3:10 'toSorted' needs an arrow callback
export function f(xs: ReadonlyArray<bigint>): bigint[] {
  return xs.toSorted();
}
