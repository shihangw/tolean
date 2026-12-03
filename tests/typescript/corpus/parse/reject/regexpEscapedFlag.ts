// expect: 2:18 a regular expression flag cannot be written as an escape
export const r = /(?:a)/g\u0069;
