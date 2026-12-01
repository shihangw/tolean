// The empty case's label reads the map without changing it, so the borrow
// check keeps its test: if (k === (m.has('b') ? 'x' : 'z')) { … } else if (k === 'y').
function step(m: Map<string, bigint>, k: string): void {
  switch (k) {
    case (m.has('b') ? 'x' : 'z'):
    case 'y':
      m.set(k, 2n);
      break;
  }
}
export function f(k: string): bigint {
  const m = new Map<string, bigint>();
  m.set('b', 1n);
  step(m, k);
  return m.get(k) ?? 0n;
}
