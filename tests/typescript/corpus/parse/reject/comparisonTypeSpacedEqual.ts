// expect: 3:16 expected an expression, found '='
export function comparison(f, a, b, c, d) {
  f(a < b, c > = d);
}
