// expect: 2:11 a top-level const initializer may read only literals and the constants declared before it
const A = B + 1;
const B = 2;
export function read(): number { return A; }
