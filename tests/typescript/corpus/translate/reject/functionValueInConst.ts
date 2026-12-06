// expect: 2:50 an arrow function may stand only as a callback
export function c(x: bigint): bigint { const f = (v: bigint) => v; return x; }
