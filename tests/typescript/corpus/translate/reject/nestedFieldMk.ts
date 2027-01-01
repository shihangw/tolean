// expect: 2:33 a field cannot have the name 'mk', which Lean declares for every structure; choose another name
export type S = { readonly a: { readonly mk: bigint } };
export function f(s: S): bigint { return s.a.mk; }
