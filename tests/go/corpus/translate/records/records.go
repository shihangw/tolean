package records

type Item struct {
	Name  string
	Price int
	Sold  bool
}

func Make(name string, price int) Item {
	return Item{Name: name, Price: price}
}

func Sell(it Item) Item {
	it.Sold = true
	return it
}

func Total(a Item, b Item) int {
	return a.Price + b.Price
}

func First(items []Item) string {
	return items[0].Name
}

func Pair(a Item, b Item) []Item {
	return []Item{a, b}
}

func Replace(a Item, b Item, i int) []Item {
	items := []Item{a, a}
	items[i] = b
	return items
}

func Add(xs []int, x int) []int {
	return append(xs, x)
}

func Both(xs []string, ys []string) int {
	return len(xs) + len(ys)
}
