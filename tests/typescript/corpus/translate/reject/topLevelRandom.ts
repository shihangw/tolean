// expect: 2:15 a top-level const initializer may not call a function
const VALUE = Math.random();
export function read(): number { return VALUE; }
