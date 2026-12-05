// expect: 2:18 'let' is not supported as a name
export type F = (let: bigint) => void;
