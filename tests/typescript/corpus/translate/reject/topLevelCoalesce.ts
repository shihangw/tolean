// expect: 3:11 '??' is not supported in a top-level const initializer
const A: number | null = null;
const B = A ?? 1;
export function read(): number { return B; }
