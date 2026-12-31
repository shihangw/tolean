// Package pointers changes structs through methods with a pointer receiver
// and through local pointers, which the output writes in the owner form.
package pointers

// Counter adds numbers and counts the additions.
type Counter struct {
	total int
	calls int
}

// NewCounter returns a new struct, so its caller owns it.
func NewCounter(start int) *Counter { return &Counter{total: start} }

// NewFull changes the struct before it returns the pointer.
func NewFull(n int) *Counter {
	c := &Counter{}
	c.Twice(n)
	return c
}

// Add changes the struct of the caller and has a result.
func (c *Counter) Add(n int) int {
	c.total += n
	c.calls++
	return c.total
}

// Twice has no result, and it changes the receiver only through Add.
func (c *Counter) Twice(n int) {
	c.Add(n)
	c.Add(n)
}

// Clear returns early.
func (c *Counter) Clear(limit int) {
	if c.total < limit {
		return
	}
	c.total = 0
}

// Split has two results.
func (c *Counter) Split() (int, int) {
	c.calls++
	return c.total / 2, c.total % 2
}

// Total only reads the struct, so it can stand in an expression.
func (c *Counter) Total() int { return c.total }

// Same only reads the struct too.
func (c *Counter) Same(n int) bool { return c.total == n }

// Run uses a pointer from NewCounter.
func Run(a int, b int) (int, int) {
	c := NewCounter(a)
	x := c.Add(b)
	c.Twice(x)
	c.Clear(100)
	return c.total, c.calls
}

// Local changes a struct that is not behind a pointer, and a copy of it.
func Local(n int) int {
	c := Counter{total: 2}
	d := c
	d.Twice(n)
	c.calls = c.Add(1)
	if d.Same(c.total) {
		d.Clear(0)
	}
	return c.calls*100 + d.total
}

// Divide panics when b is zero, after the counter changed.
func Divide(n int, b int) int {
	c := NewFull(n)
	half, odd := c.Split()
	c.total = half / b
	return c.Total() + odd
}
