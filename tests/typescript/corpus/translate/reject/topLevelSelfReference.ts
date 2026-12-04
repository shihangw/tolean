// expect: 2:11 a top-level const initializer may read only literals and the constants declared before it
const A = A + 1;
export function read(): number { return A; }
