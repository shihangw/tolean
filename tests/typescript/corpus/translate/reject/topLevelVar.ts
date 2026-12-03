// expect: 2:1 'var' is not supported here
var VALUE = 1n;
export function read(): bigint { return VALUE; }
