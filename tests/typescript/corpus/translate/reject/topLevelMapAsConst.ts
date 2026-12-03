// expect: 2:32 'as const' applies only to a literal
const M: Map<string, number> = new Map([["a", 1]]) as const;
export function read(): number { return M.size; }
