// expect: 2:25 a function type may not name a type parameter
export function a<T>(f: (x: T) => T, x: T): T { return f(x); }
