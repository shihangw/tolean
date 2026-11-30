// expect: 4:3 a handler may read its binding only in a file without error classes
class C extends Error {}
export function refused(): bigint {
  try {
    throw new Error("first");
  } catch (C) {
    throw new C("second");
  }
}
