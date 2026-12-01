package p

// Self compares a parameter with an expression of itself: a split on the
// comparison must not rewrite the parameter inside the expression.
func Self(p0 int) string {
v := p0 != 666-p0
if v {
v = false
}
return "a"
}

// Switched does the same in a branch of a switch.
func Switched(p0 int, p1 int) string {
switch (p1 + p1) + (p1 + p1) {
default:
return "b"
case 507, 366:
if p0 == 666-p0 {
return "c"
}
return "a"
}
}

// Dead leaves a branch that no input reaches, behind a flag that the first
// branch clears.
func Dead(p0 bool, p1 int) bool {
v := p1 == 3 && p0
if v {
v = false
}
if v {
return p0
}
return v && p0
}

// Wide computes from a constant that wraps, then branches on each result.
func Wide(p0 bool, p1 int) bool {
v57 := p1 == 851 && p0
v58 := -p1 + (851 - p1)
if v57 {
v57 = false
}
if v58 > 0 {
v58 = 0
}
if v57 {
if v58 != 455 {
return p0
}
return p0 == v57
}
v61 := (v58 - 368) % 2
if v61 > 0 {
v61 = 0
}
return v57 && p0
}
