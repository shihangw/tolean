// expect: 2:39 a field cannot have the name 'mk', which Lean declares for every structure; choose another name
export type U = { readonly kind: 'a'; readonly mk: bigint } | { readonly kind: 'b'; readonly v: bigint };
export function f(u: U): bigint { if (u.kind === 'a') return u.mk; return u.v; }
