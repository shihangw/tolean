// In a file with error classes, the RangeError of `**` is `Thrown.error` of
// `JSError.rangeError`, next to the errors that the file throws itself.
export class Negative extends Error {}

export function power(a: bigint, b: bigint): bigint {
  if (a < 0n) throw new Negative("negative base");
  const p = a ** b;
  return p;
}
