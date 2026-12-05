// expect: 2:47 put the result type of a function type in parentheses
export type F = (x: bigint) => (y: bigint) => { a: bigint };
