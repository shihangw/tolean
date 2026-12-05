// expect: 7:13 the property 'index' of a 'match' result is not supported; only its elements and its length are
export function f(s: string): number {
  const m = s.match(/(?:a)/);
  if (m === null) {
    return -1;
  }
  const k = m.index;
  return 0;
}
