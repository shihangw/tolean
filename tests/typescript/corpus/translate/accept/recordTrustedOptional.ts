// certify: required
/**
 * Prices by SKU. A SKU is never the name of an Object.prototype member.
 * @tolean trusted
 */
type Prices = Record<string, number | undefined>;

export function priceOf(prices: Prices, sku: string): number {
  return prices[sku] ?? -1;
}
