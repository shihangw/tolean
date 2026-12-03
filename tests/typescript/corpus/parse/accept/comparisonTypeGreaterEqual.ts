export function comparison(f, a, b, c, d) {
  f(a < b, c >= d);
  f(a < b, c >> d);
  f(a < b, c >>> d);
  f(a < b, c >>= d);
}
