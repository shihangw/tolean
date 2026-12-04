// expect: 3:1 a readonly array, tuple, map or set constant cannot fill a mutable declared type
const P: readonly [number, string] = [4, "s"];
const [A, B]: [number, string] = P;
export function read(): number { return A; }
