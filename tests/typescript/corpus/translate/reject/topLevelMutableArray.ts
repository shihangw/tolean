// expect: 2:27 a top-level array, object, map or set constant must have a readonly type
const XS: Array<number> = [1, 2];
export function read(): number { return XS.length; }
