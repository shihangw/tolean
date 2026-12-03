// expect: 2:1 top-level statements other than declarations are not supported
console.log(1n);
export function read(): bigint { return 1n; }
