// expect: 2:40 'as const' applies only to a literal
const M: ReadonlyMap<string, number> = (new Map([["a", 1]])) as const;
export function read(): number { return M.size; }
