// expect: 4:11 JavaScript labels are not supported
export function f(xs: number[]): void {
  for (const x of xs) {
    break outer
  }
}
