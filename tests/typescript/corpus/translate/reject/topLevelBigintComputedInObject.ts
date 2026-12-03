// expect: 4:14 inside an object literal
interface P { readonly a: bigint }
const D = 2n;
const A: P = { a: 6n / D };
export function read(): bigint { return A.a; }
