// expect: 3:24 a field cannot have the name 'mk', which Lean declares for every structure; choose another name
export type K = 'mk' | 'b';
export type R = Record<K, bigint>;
