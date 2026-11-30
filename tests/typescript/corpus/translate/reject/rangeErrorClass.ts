// expect: 2:1 'RangeError' would hide the global RangeError
export class RangeError extends Error {}
export function f(): bigint { return 1n; }
