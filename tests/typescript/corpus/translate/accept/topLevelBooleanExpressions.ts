const BASE = 10;
const BIG = 3n;
const NAME = "tier";
const SMALL = BASE * 2 < 30 && BASE >= 10 && BASE <= 10 && BASE > 9 && BASE !== 3;
const BIG_ORDER = BIG > 2n && BIG <= 3n && BIG >= 3n && BIG < 4n;
const TEXT_ORDER = NAME < "zz" && NAME > "a" && NAME <= "tier" && NAME >= "tier";
const SAME = NAME === "tier" && NAME !== "x" && SMALL === true && BIG === 3n && BIG !== 4n &&
  !(!BIG_ORDER || !TEXT_ORDER);
const PICK = SAME ? "same" : "other";

export function flags(): boolean { return SMALL && BIG_ORDER && TEXT_ORDER && SAME; }
export function pick(): string { return PICK; }
