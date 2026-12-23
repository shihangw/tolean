package storerun

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"strings"
	"testing"
)

var functions = map[string]func() int{
	"SharedWrite":           SharedWrite,
	"AppendInPlace":         AppendInPlace,
	"AppendGrows":           AppendGrows,
	"AppendSelf":            AppendSelf,
	"CalleeWrites":          CalleeWrites,
	"CopyOverlap":           CopyOverlap,
	"ReslicePastLen":        ReslicePastLen,
	"ArrayCopies":           ArrayCopies,
	"ArrayValues":           ArrayValues,
	"StructCopies":          StructCopies,
	"PointerAlias":          PointerAlias,
	"PointerToElement":      PointerToElement,
	"LinkedList":            LinkedList,
	"MapShares":             MapShares,
	"MapStructKey":          MapStructKey,
	"NilMapRead":            NilMapRead,
	"NilSlice":              NilSlice,
	"Methods":               Methods,
	"NamedType":             NamedType,
	"Variadic":              Variadic,
	"Recursion":             Recursion,
	"NamedResults":          NamedResults,
	"Swap":                  Swap,
	"Redeclare":             Redeclare,
	"LoopVariables":         LoopVariables,
	"LoopControl":           LoopControl,
	"RangeSeesWrites":       RangeSeesWrites,
	"RangeArrayCopies":      RangeArrayCopies,
	"RangeAssigns":          RangeAssigns,
	"Switches":              Switches,
	"Wrapping":              Wrapping,
	"Shifts":                Shifts,
	"Bits":                  Bits,
	"Division":              Division,
	"ExactConstants":        ExactConstants,
	"Strings":               Strings,
	"ConstantLen":           ConstantLen,
	"ShortCircuit":          ShortCircuit,
	"NewValue":              NewValue,
	"ZeroStruct":            ZeroStruct,
	"PanicIndex":            PanicIndex,
	"PanicSlice":            PanicSlice,
	"PanicMake":             PanicMake,
	"PanicNilPointer":       PanicNilPointer,
	"PanicNilMap":           PanicNilMap,
	"PanicDivide":           PanicDivide,
	"PanicShift":            PanicShift,
	"PanicAfterWrite":       PanicAfterWrite,
	"PanicArrayPointerLate": PanicArrayPointerLate,
	"PanicArrayInSliceLate": PanicArrayInSliceLate,
	"PanicArrayOrder":       PanicArrayOrder,
	"PanicArrayIndexLate":   PanicArrayIndexLate,
	"ArrayParts":            ArrayParts,
	"UnevaluatedLen":        UnevaluatedLen,
	"PanicEvaluatedLen":     PanicEvaluatedLen,
	"Constants":             Constants,
	"TypedIota":             TypedIota,
	"InitOrder":             InitOrder,
	"InitValues":            InitValues,
	"InitResults":           InitResults,
	"InitFunctions":         InitFunctions,
	"InitShadowed":          InitShadowed,
	"GlobalWrites":          GlobalWrites,
	"ShadowsPackage":        ShadowsPackage,
	"Errors":                Errors,
	"ErrorValues":           ErrorValues,
}

// kinds gives the interpreter's name for a panic, by a part of the message
// that gc prints.
var kinds = map[string]string{
	"index out of range":             "indexOutOfRange",
	"slice bounds out of range":      "sliceOutOfRange",
	"makeslice":                      "makeSliceSize",
	"nil pointer dereference":        "nilDereference",
	"assignment to entry in nil map": "nilMapWrite",
	"integer divide by zero":         "divideByZero",
	"negative shift amount":          "negativeShift",
}

// outcome is the result of f, or the kind of its panic.
func outcome(f func() int) (out string) {
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprint(r)
			for text, kind := range kinds {
				if strings.Contains(out, text) {
					out = kind
				}
			}
		}
	}()
	return fmt.Sprint(f())
}

// TestExpected checks expected.txt against Go, and that it has every exported
// function. UPDATE=1 writes it.
func TestExpected(t *testing.T) {
	file, err := parser.ParseFile(token.NewFileSet(), "programs.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	var lines []string
	for _, d := range file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || !fn.Name.IsExported() {
			continue
		}
		f, ok := functions[fn.Name.Name]
		if !ok {
			t.Fatalf("%s is missing from the table in this test", fn.Name.Name)
		}
		lines = append(lines, fn.Name.Name+" "+outcome(f))
	}
	got := strings.Join(lines, "\n") + "\n"
	if os.Getenv("UPDATE") == "1" {
		if err := os.WriteFile("expected.txt", []byte(got), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile("expected.txt")
	if err != nil {
		t.Fatal(err)
	}
	if got != string(want) {
		t.Errorf("expected.txt differs from Go:\n%s", got)
	}
}
