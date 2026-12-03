// expect: 2:1 top-level destructuring is not supported
const { value } = { value: 1n };
export function read(): bigint { return value; }
