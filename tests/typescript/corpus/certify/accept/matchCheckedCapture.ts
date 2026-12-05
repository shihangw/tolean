// certify: required
export function longCapture(subject: string): boolean {
  const pieces = subject.match(/(?:(a+)(b)?)/u);
  return pieces === null ? false : pieces.filter(part => part !== undefined).every(part => {
    const long = (part ?? "").length > 1;
    return long;
  });
}
