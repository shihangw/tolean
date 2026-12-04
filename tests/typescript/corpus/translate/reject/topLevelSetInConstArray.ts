// expect: 2:12 a top-level Set constant must have a readonly declared type
const T = [new Set<number>([1])] as const;
export function read(): number { return T.length; }
