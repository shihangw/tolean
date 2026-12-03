// expect: 2:15 a top-level const initializer must be a primitive literal
const VALUE = make();
function make(): bigint { return 1n; }
export function read(): bigint { return VALUE; }
