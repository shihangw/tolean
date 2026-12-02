// expect: 2:1 a 'const' needs a value
const VALUE: bigint;
export function read(): bigint { return VALUE; }
