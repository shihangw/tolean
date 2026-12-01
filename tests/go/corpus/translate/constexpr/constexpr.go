package constexpr

// Weekday counts up from Sunday with iota. The specs without values repeat
// the typed spec before them, so each one is a Weekday.
type Weekday int

const (
	Sunday Weekday = iota + 1
	Monday
	Tuesday
)

// Small is exact although Big does not fit int64.
const Big = 1 << 70

const Small = Big >> 68

// Quot and Rem truncate toward zero and follow the dividend, as Go does.
const Neg = -7

const (
	Quot = Neg / 2
	Rem  = Neg % 2
)

// Greeting and Loud are a string and a bool built from other constants.
const Hello = "hi"

const Greeting = Hello + ", " + Hello

const Loud = Greeting != Hello && !false

func Next(d Weekday) Weekday {
	if d == Tuesday {
		return Sunday
	}
	return d + Monday - Sunday
}

func Scale(n int) int {
	return n*Small + Quot - Rem
}

func Greet(name string) string {
	if Loud {
		return Greeting + " " + name
	}
	return name
}
