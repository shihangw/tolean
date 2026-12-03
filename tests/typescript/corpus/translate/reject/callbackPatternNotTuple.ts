// expect: 3:18 an array pattern parameter needs an array of tuples, such as [bigint, string][]
export function f(xs: ReadonlyArray<ReadonlyArray<bigint>>): ReadonlyArray<bigint> {
  return xs.map(([a]) => a);
}
