// `**` on bigints with an exponent that is not a literal throws a RangeError
// when the exponent is negative. The output tests the exponent first and
// throws `JSError.rangeError`, whose message the program cannot read.
export function power(a: bigint, b: bigint): bigint {
  return a ** b;
}

export function scaled(a: bigint, b: bigint): bigint {
  const p: bigint = (a + 1n) ** (b - 1n);
  let q = p ** b;
  q = q + 1n;
  return q;
}

export function always(a: bigint): bigint {
  return a ** -1n;
}

export function caller(a: bigint, b: bigint): bigint {
  const x = power(a, b);
  return x * 2n;
}
