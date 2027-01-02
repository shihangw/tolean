// expect: 2:19 a field cannot have the name 'mk', which Lean declares for every structure; choose another name
export type S = { readonly mk: bigint };
export function f(s: S): bigint { return s.mk; }
