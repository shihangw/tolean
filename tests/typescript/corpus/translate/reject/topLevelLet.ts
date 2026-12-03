// expect: 2:1 top-level let and var are not supported
let VALUE = 1n;
export function read(): bigint { return VALUE; }
