// Parenthesized assignments are expressions, not arrow parameter lists.
function assign(x: bigint): bigint {
  const y = (x = 0n);
  const z = (x = (1n + 2n));
  return y + z;
}
