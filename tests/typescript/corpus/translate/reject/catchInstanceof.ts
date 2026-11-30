// expect: 6:12 instanceof may test only a caught error against RangeError
export function refused(): boolean {
  try {
    throw new Error("first");
  } catch (error) {
    return error instanceof Error;
  }
}
