// `BigInt(x)` on a number throws a RangeError when `x` is not integral, as
// for 0.5, NaN and Infinity. The output tests `JSNumber.toBigInt?` first and
// throws `JSError.rangeError`.
export function toBig(x: number): bigint {
  return BigInt(x);
}

export function doubled(x: number): bigint {
  const b = BigInt(x / 2);
  return b * 2n;
}

export function caller(x: number): bigint {
  const b = toBig(x);
  return b + 1n;
}
