// expect: 2:32 a top-level array, object, map or set constant must have a readonly type
const M: Map<string, number> = new Map([["a", 1]]);
export function read(): number { return M.get("a") ?? 0; }
