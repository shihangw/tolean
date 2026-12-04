// expect: 3:8 JavaScript labels are not supported
export function f(xs: number[]): void {
  outer: for (const x of xs) {
    if (x > 1) break
  }
}
