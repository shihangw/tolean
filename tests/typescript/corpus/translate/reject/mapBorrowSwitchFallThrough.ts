// expect: 3:3 a map borrow may hold only set, delete
function post(m: Map<string, bigint>, k: string): void {
  switch (k) {
    case 'a':
      m.set(k, 1n);
    case 'b':
      m.set(k, 2n);
      break;
  }
}

export function f(k: string): bigint {
  const m = new Map<string, bigint>();
  post(m, k);
  return m.get(k) ?? 0n;
}
