// expect: 2:48 must be the whole value of a declaration or a return
export function f(a: bigint): bigint { return (a ** -1n) + 1n; }
