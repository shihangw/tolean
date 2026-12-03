export function comparisons(f, a, b, c, d) {
  const plain = f(a < b, c > d);
  const plus = f(a < b, c > +d);
  const minus = f(a < b, c > -d);
  return plain && plus && minus;
}
