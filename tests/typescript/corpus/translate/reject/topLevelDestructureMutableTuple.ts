// expect: 3:1 a top-level constant that reads an array, tuple, map or set constant must have a readonly declared type
const P: readonly [number, string] = [4, "s"];
const [A, B]: [number, string] = P;
export function read(): number { return A; }
