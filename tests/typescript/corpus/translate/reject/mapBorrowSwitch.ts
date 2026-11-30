// expect: 3:3 a function that returns void must be a map borrow, which changes its Map parameters: a map borrow may hold only set, delete and throw statements, calls that pass its maps on, const declarations, if statements, for…of loops over a variable and early returns, and its expressions may only read values, with get, has, fields and operators, and call no other function
function post(m: Map<string, bigint>, k: string, delta: bigint): void {
  switch (k) {
    case 'a':
      m.set(k, delta);
      return;
  }
}
export function f(): bigint {
  const m = new Map<string, bigint>();
  post(m, 'a', 1n);
  return m.get('a') ?? 0n;
}
