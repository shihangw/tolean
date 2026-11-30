// expect: 6:11 tolean supports only 'throw new Error(message)'
export function refused(): bigint {
  try {
    throw new Error("first");
  } catch (error) {
    throw error;
  }
}
