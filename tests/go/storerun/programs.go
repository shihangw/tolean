// Package storerun holds small Go functions that the store interpreter,
// tolean/Go/Spec/Run.lean, must run as Go does. expected.txt has the result
// of each one. storerun_test.go checks it against Go, and tests/go/Run.lean
// checks it against the interpreter.
package storerun

import (
	"errors"
	"fmt"
)

type point struct{ x, y int }

type node struct {
	val  int
	next *node
}

type celsius int

type grid [2][3]int

type stack struct{ items []int }

func (s *stack) push(v int) { s.items = append(s.items, v) }

func (s *stack) pop() (int, bool) {
	if len(s.items) == 0 {
		return 0, false
	}
	v := s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return v, true
}

func (p point) moved(d int) point {
	p.x += d
	return p
}

func (c celsius) double() celsius { return c * 2 }

func sum(xs ...int) int {
	t := 0
	for _, x := range xs {
		t += x
	}
	return t
}

func fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * fact(n-1)
}

func divmod(a, b int) (q, r int) {
	q = a / b
	r = a % b
	return
}

func setFirst(xs []int, v int) { xs[0] = v }

func SharedWrite() int {
	s := []int{1, 2, 3, 4}
	t := s[1:3]
	t[0] = 9
	return s[1]
}

func AppendInPlace() int {
	s := []int{1, 2, 3, 4}
	t := s[:2]
	u := append(t, 9)
	return s[2]*10 + len(u)
}

func AppendGrows() int {
	s := []int{1, 2}
	t := append(s, 3)
	t[0] = 7
	return s[0]*100 + t[0]*10 + len(t)
}

func AppendSelf() int {
	s := []int{1, 2}
	s = append(s, s...)
	return s[0]*1000 + s[1]*100 + s[2]*10 + s[3]
}

func CalleeWrites() int {
	s := []int{1, 2}
	setFirst(s, 8)
	return s[0]
}

func CopyOverlap() int {
	s := []int{1, 2, 3, 4}
	n := copy(s[1:], s)
	return n*10000 + s[0]*1000 + s[1]*100 + s[2]*10 + s[3]
}

func ReslicePastLen() int {
	s := make([]int, 1, 3)
	return len(s[:3])*10 + cap(s[1:])
}

func ArrayCopies() int {
	a := [3]int{1, 2, 3}
	b := a
	b[0] = 9
	c := a[:]
	c[1] = 8
	return a[0]*100 + a[1]*10 + b[0]
}

func ArrayValues() int {
	var g grid
	g[1][2] = 5
	h := g
	h[1][2] = 6
	if g == h {
		return -1
	}
	return g[1][2]*10 + h[1][2]
}

func StructCopies() int {
	p := point{1, 2}
	q := p
	q.x = 5
	r := &p
	r.y = 7
	return p.x*100 + p.y*10 + q.x
}

func PointerAlias() int {
	x := 1
	p := &x
	q := p
	*q = 4
	if p != q {
		return -1
	}
	return x
}

func PointerToElement() int {
	s := []point{{1, 2}, {3, 4}}
	p := &s[1]
	p.x = 9
	s = append(s, point{5, 6})
	p.y = 8
	return s[1].x*10 + s[1].y
}

func LinkedList() int {
	var head *node
	for i := 1; i <= 4; i++ {
		head = &node{val: i, next: head}
	}
	t := 0
	for n := head; n != nil; n = n.next {
		t = t*10 + n.val
	}
	return t
}

func MapShares() int {
	m := map[string]int{"a": 1}
	n := m
	n["b"] = 2
	n["a"] += 5
	delete(m, "zz")
	v, ok := m["c"]
	if ok || v != 0 {
		return -1
	}
	return len(m)*10 + m["a"]
}

func MapStructKey() int {
	m := map[point]int{{1, 2}: 3}
	m[point{1, 2}] = 4
	return len(m)*10 + m[point{x: 1, y: 2}]
}

func NilMapRead() int {
	var m map[int]int
	delete(m, 1)
	return m[3] + len(m)
}

func NilSlice() int {
	var s []int
	if s != nil || s[:] != nil {
		return -1
	}
	for range s {
		return -2
	}
	return len(append(s, 1))
}

func Methods() int {
	var s stack
	s.push(3)
	s.push(4)
	a, _ := s.pop()
	b, _ := s.pop()
	_, ok := s.pop()
	if ok {
		return -1
	}
	p := point{1, 2}
	q := &p
	return a*1000 + b*100 + q.moved(5).x*10 + p.x
}

func NamedType() int {
	c := celsius(20)
	return int(c.double() + 1)
}

func Variadic() int {
	return sum()*100 + sum(1, 2)*10 + sum([]int{1, 1}...)
}

func Recursion() int { return fact(5) }

func NamedResults() int {
	q, r := divmod(-7, 2)
	return q*10 + r
}

func Swap() int {
	a, b := 1, 2
	a, b = b, a
	s := []int{5, 6, 7}
	i := 0
	i, s[i] = 2, 9
	return a*1000 + b*100 + s[0]*10 + i
}

func Redeclare() int {
	a := 1
	a, b := 2, 3
	{
		a, c := 7, 8
		b += a + c
	}
	return a*100 + b
}

func LoopVariables() int {
	var ps []*int
	for i := 0; i < 3; i++ {
		ps = append(ps, &i)
	}
	t := 0
	for _, p := range ps {
		t = t*10 + *p + 1
	}
	return t
}

func LoopControl() int {
	t := 0
	for i := 0; ; i++ {
		if i == 2 {
			continue
		}
		if i > 4 {
			break
		}
		t = t*10 + i
	}
	for i := range 3 {
		t += i
	}
	return t
}

func RangeSeesWrites() int {
	s := []int{1, 2, 3}
	t := 0
	for i, x := range s {
		if i == 0 {
			s[1] = 9
			s = append(s, 4)
		}
		t = t*10 + x
	}
	return t
}

func RangeArrayCopies() int {
	a := [3]int{1, 2, 3}
	t := 0
	for i, x := range a {
		a[2] = 9
		t = t*10 + x + i
	}
	return t
}

func RangeAssigns() int {
	var i, x int
	for i, x = range []int{4, 5} {
	}
	return i*10 + x
}

func Switches() int {
	t := 0
	for i := 0; i < 4; i++ {
		switch y := i * 2; y {
		default:
			t += 1000
		case 0, 4:
			t += 1
		case 2:
			if t > 0 {
				break
			}
			t += 500
		}
	}
	switch {
	case t > 5000:
		return -1
	case t > 5:
		return t
	}
	return -2
}

func Wrapping() int {
	var a int8 = 127
	a++
	var b uint8 = 3
	b -= 5
	c := int32(-2147483648)
	c = -c
	if c != -2147483648 {
		return -1
	}
	return int(a)*1000 + int(b)
}

func Shifts() int {
	var a int8 = -5
	var n uint = 9
	var u uint8 = 200
	return int(a>>1)*1000 + int(a>>n)*100 + int(u<<1)*10 + 1<<3
}

func Bits() int {
	a, b := 12, 10
	var u uint8 = 5
	return (a&b)*1000000 + (a|b)*10000 + (a^b)*100 + (a &^ b) + int(^u) + ^a
}

func Division() int { a, b := -7, 2; return (a/b)*10 + a%b }

func ExactConstants() int { return 1 << 62 * 4 / 8 >> 58 }

func Strings() int {
	s := "hé"
	t := s + "!"
	if !(s < t) || t <= s || s == t {
		return -1
	}
	return len(t)*1000 + int(s[1])
}

func ConstantLen() int {
	var p *[4]int
	n := 0
	for range p {
		n++
	}
	return len(p)*10 + n
}

func ShortCircuit() int {
	var p *point
	if p != nil && p.x == 0 || p == nil {
		return 1
	}
	return 0
}

func NewValue() int {
	p := new(int)
	*p += 3
	q := new(point)
	q.x = *p
	return q.x*10 + q.y
}

func ZeroStruct() int {
	var s struct {
		a int
		b []int
		c map[string]bool
		d *point
	}
	if s.b == nil && s.c == nil && s.d == nil && !s.c["x"] {
		return s.a + 1
	}
	return 0
}

func PanicIndex() int { s := []int{1}; i := 1; return s[i] }

func PanicSlice() int { s := []int{1}; i := 2; return len(s[i:]) }

func PanicMake() int { n := -1; return len(make([]int, n)) }

func PanicNilPointer() int { var p *point; return p.x }

func PanicNilMap() int { var m map[int]int; m[1] = 2; return 0 }

func PanicDivide() int { z := 0; return 1 / z }

func PanicShift() int { n := -1; x := 8; return x >> n }

func PanicAfterWrite() int {
	s := []int{1}
	i := 5
	s[0], s[i] = 2, 3
	return s[0]
}

// The left side of an assignment is tested after the right side is evaluated,
// also for an element of an array inside a slice or behind a pointer.

func PanicArrayPointerLate() int {
	var p *[2]int
	z := 0
	p[0] = 1 / z
	return 0
}

func PanicArrayInSliceLate() int {
	var s [][2]int
	z := 0
	s[0][0] = 1 / z
	return 0
}

func PanicArrayOrder() int {
	var s []int
	var p *[2]int
	s[0], p[0] = 1, 2
	return 0
}

func PanicArrayIndexLate() int {
	var a [2]struct{ b [3]int }
	i, z := 7, 0
	a[1].b[i] = 1 / z
	return 0
}

func ArrayParts() int {
	s := [][2]int{{1, 2}, {3, 4}}
	p := &s[1]
	p[0] = 5
	(*p)[1]++
	m := map[string][2]int{"a": {7, 8}}
	i := 1
	return s[1][0]*1000 + s[1][1]*100 + m["a"][i]*10 + [2]int{1, 2}[i]
}

// len, cap and range without a value do not evaluate an array.
func UnevaluatedLen() int {
	var s [][3]int
	var p *[3]int
	var e []int
	n := 0
	for range &s[4] {
		n++
	}
	for i := range [2]int{e[0], int(e[1])} {
		n += i
	}
	return n*1000 + len(&s[0])*100 + cap(&(*p))*10 + len([2]int{e[0]})
}

func failing() int { s := []int{}; return s[0] }

func PanicEvaluatedLen() int { return len([2]int{failing()}) }

// Package initialization. The functions below only read these variables, except
// GlobalWrites, whose variable has no other reader, because the test runs all
// of them in one process.

const (
	kb = 1 << (10 * (iota + 1))
	mb
	_
	big = mb * mb * mb * mb
)

const typed celsius = later + 1

const later = 4

type weekday uint8

const (
	sunday weekday = iota
	monday
	tuesday
)

var trace []int

func note(v int) int {
	trace = append(trace, v)
	return v
}

var (
	first  = note(second + 1)
	second = note(third() + 1)
	fourth = note(9)
)

func third() int { return fifth }

var fifth = note(3)

var quotient, remainder = divmod(17, 5)

var one, two = note(1), note(2)

var limit int8 = 100

var table = map[string][]int{"a": {1, 2}, "b": nil}

var shadowed = readsLocal()

func readsLocal() int {
	limit := 5
	return limit
}

var initialized int

func init() { initialized = second * 10 }

func init() { initialized += len(trace) }

var counter struct{ n int }

func bump() int {
	counter.n++
	return counter.n
}

func Constants() int {
	const (
		a = iota * 10
		b
		c, d = iota, iota + 1
	)
	const small int8 = 7
	return kb/1024*10000 + mb>>20*1000 + int(typed)*100 + b + c + d + big>>80 + int(small)
}

func TypedIota() int {
	d := tuesday
	d -= 3
	return int(d)*10 + int(monday)
}

func InitOrder() int {
	t := 0
	for _, v := range trace {
		t = t*10 + v
	}
	return t
}

func InitValues() int { return first*100 + second*10 + fifth + fourth + one + two }

func InitResults() int { return quotient*10 + remainder }

func InitFunctions() int { return initialized }

func InitShadowed() int { return shadowed*1000 + int(limit) + len(table["a"]) + len(table) }

func GlobalWrites() int {
	p := &counter
	bump()
	p.n += 5
	return bump()
}

func ShadowsPackage() int {
	first := 1
	{
		const kb = 3
		first += kb
	}
	return first
}

func parity(n int) (int, error) {
	if n < 0 {
		return 0, errors.New("negative")
	}
	return n % 2, nil
}

func wrapped(n int) (int, error) {
	r, err := parity(n)
	if err != nil {
		return -1, fmt.Errorf("%w in wrapped", err)
	}
	return r + 10, err
}

type failure struct {
	code int
	err  error
}

func Errors() int {
	a, err := wrapped(3)
	if err != nil {
		return 0
	}
	b, err := wrapped(-3)
	if err == nil {
		return 1
	}
	return a*10 + b
}

func ErrorValues() int {
	var err error
	t := 0
	if nil == err {
		t++
	}
	f := failure{code: 2}
	if f.err == nil {
		t += 10
	}
	f.err = errors.New("set")
	g := f
	f.err = nil
	if g.err != nil && f.err == nil {
		t += 100
	}
	switch g.err {
	case nil:
		return 0
	default:
		t += 1000
	}
	err = fmt.Errorf("%w", nil)
	if err != nil {
		t += 10000
	}
	return t
}
