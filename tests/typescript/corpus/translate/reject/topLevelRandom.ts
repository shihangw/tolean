// expect: 2:15 a top-level const initializer must be a primitive literal
const VALUE = Math.random();
export function read(): number { return VALUE; }
