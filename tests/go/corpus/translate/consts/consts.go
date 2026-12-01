package consts

const Limit = 100

const (
	Fee     int64 = 3
	Prefix        = "id-"
	Enabled bool  = true
)

func Capped(n int) int {
	if n > Limit {
		return Limit
	}
	return n
}

func Charge(amount int64) int64 {
	if Enabled {
		return amount + Fee
	}
	return amount
}

func Label(name string) string {
	return Prefix + name
}

var fallback string

func NameOr(name string) string {
	if name == "" {
		return fallback
	}
	return name
}

// Level counts up from Low with iota; the specs without values repeat it.
type Level int

const (
	Low Level = iota
	Mid
	High
)

// KB and Page are constant expressions of other constants.
const KB = 1 << 10

const Page = 4 * KB

func Severity(n int) Level {
	if n >= Page {
		return High
	}
	if n >= KB {
		return Mid
	}
	return Low
}
