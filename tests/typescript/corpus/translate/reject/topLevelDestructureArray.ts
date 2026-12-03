// expect: 2:17 a top-level array pattern must destructure a tuple
const [first] = [1, 2] as const;
export function read(): number { return first; }
