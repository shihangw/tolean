// expect: 2:15 a top-level const initializer may not construct an object with new
const VALUE = new Date(0);
export function read(): number { return VALUE.getTime(); }
