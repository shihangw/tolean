// expect: 3:3 'Error' would hide the function or global Error
export function refused(): bigint {
  try {
    throw new Error("first");
  } catch (Error) {
    throw new Error("second");
  }
}
