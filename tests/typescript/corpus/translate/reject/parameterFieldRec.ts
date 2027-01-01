// expect: 2:24 a field cannot have the name 'rec', which Lean declares for every structure; choose another name
export function f(s: { readonly rec: bigint }): bigint { return s.rec; }
