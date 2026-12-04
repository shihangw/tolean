// expect: 2:1 top-level let and var are not supported; a module binding must be const
let [value] = [1] as const;
export function read(): number { return value; }
