// expect: 2:15 a top-level const initializer must be a primitive literal
const VALUE = new Date(0);
export function read(): number { return VALUE.getTime(); }
