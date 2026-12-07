// A file without error classes, whose function throws a plain Error.
export function parseCount(text: string): bigint {
  if (text === 'one') {
    return 1n;
  }
  if (text === 'five') {
    return 5n;
  }
  throw new Error(`unknown count: ${text}`);
}
