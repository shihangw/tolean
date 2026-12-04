// expect: 2:1 a rest element is not supported in a top-level pattern
const [first, ...rest]: readonly [number, number] = [1, 2];
export function read(): number { return first; }
