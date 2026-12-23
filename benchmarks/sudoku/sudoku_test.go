package satbench

// The same Sudoku three ways: trail.go here, go-sat here, and
// ../sudoku/sudoku.hew outside. Copy into ../sat to run; see ../README.md.
//
// trail.go is given its clauses in the order the hew program adds them and
// is reset by copying into buffers it already owns, as the hew program is.
// It must therefore take the same path, so the conflict counts must agree.

import (
	"fmt"
	"testing"

	"github.com/spjmurray/go-sat/pkg/cdcl"
)

var grids = []struct{ name, clues string }{
	{"gosat", "600003204040200090008000050009030000000600000306000540803002400000180060165070008"},
	{"escargot", "100007090030020008009600500005300900010080002600004000300000010040000007007000300"},
	{"inkala", "800000000003600000070090200050007000000045700000100030001000068008500010090000400"},
	{"nugget", "000000039000001005003050800008090006070002000100400000009080050020000600400700000"},
}

var answers = map[string]string{
	"gosat":    "691753284547218396238496157489531672752649831316827549873962415924185763165374928",
	"escargot": "162857493534129678789643521475312986913586742628794135356478219241935867897261354",
	"inkala":   "812753649943682175675491283154237896369845721287169534521974368438526917796318452",
	"nugget":   "751846239892371465643259871238197546974562318165438927319684752527913684486725193",
}

func cell(i, j, d int) int { return 81*i + 9*j + d }

func member(kind, a, b, k int) int {
	switch kind {
	case 0:
		return cell(a, b, k)
	case 1:
		return cell(a, k, b)
	case 2:
		return cell(k, a, b)
	}
	return cell(a/3*3+k/3, a%3*3+k%3, b)
}

func rules() *Solver {
	s := New(729)
	for a := range 9 {
		for b := range 9 {
			var c []Lit
			for d := range 9 {
				c = append(c, mkLit(cell(a, b, d), false))
			}
			s.AddClause(c)
			for kind := range 4 {
				for x := range 9 {
					for y := x + 1; y < 9; y++ {
						s.AddClause([]Lit{mkLit(member(kind, a, b, x), true),
							mkLit(member(kind, a, b, y), true)})
					}
				}
			}
		}
	}
	return s
}

func into[T any](dst, src [][]T) [][]T {
	for len(dst) < len(src) {
		dst = append(dst[:cap(dst)], nil)
	}
	dst = dst[:len(src)]
	for i, x := range src {
		dst[i] = append(dst[i][:0], x...)
	}
	return dst
}

func (s *Solver) reset(b *Solver) {
	s.nvars = b.nvars
	s.clauses = into(s.clauses, b.clauses)
	s.watches = into(s.watches, b.watches)
	s.value = append(s.value[:0], b.value...)
	s.level = append(s.level[:0], b.level...)
	s.reason = append(s.reason[:0], b.reason...)
	s.seen = append(s.seen[:0], b.seen...)
	s.trail = append(s.trail[:0], b.trail...)
	s.lim = s.lim[:0]
	s.qhead = 0
}

func (s *Solver) give(clues string) {
	for k, r := range clues {
		if r != '0' {
			s.AddClause([]Lit{mkLit(cell(k/9, k%9, int(r-'1')), false)})
		}
	}
}

func (s *Solver) grid() string {
	out := ""
	for k := range 81 {
		for d := range 9 {
			if s.value[cell(k/9, k%9, d)] == 1 {
				out += fmt.Sprint(d + 1)
			}
		}
	}
	return out
}

func BenchmarkSudokuTrail(b *testing.B) {
	base := rules()
	for _, phase := range []bool{false, true} {
		for _, g := range grids {
			b.Run(fmt.Sprintf("%s/guess=%v", g.name, !phase), func(b *testing.B) {
				s := &Solver{phase: phase}
				for range b.N {
					s.reset(base)
					s.conflicts = 0
					s.give(g.clues)
					if !s.Solve() {
						b.Fatal("unsatisfiable")
					}
				}
				b.StopTimer()
				b.ReportMetric(float64(s.conflicts), "conflicts")
				if want := answers[g.name]; s.grid() != want {
					b.Fatalf("got %s, want %s", s.grid(), want)
				}
			})
		}
	}
}

type at struct{ i, j, n int }

func BenchmarkSudokuGoSat(b *testing.B) {
	m := cdcl.NewModel[at]()
	// Every cell first, so that go-sat numbers its variables, and therefore
	// guesses them, in the same order as the others.
	for kind := range 4 {
		for a := range 9 {
			for c := range 9 {
				var g []at
				for k := range 9 {
					v := member(kind, a, c, k)
					g = append(g, at{v / 81, v / 9 % 9, v % 9})
				}
				if kind == 0 {
					m.AtLeastOneOf(g...)
				}
				m.AtMostOneOf(g...)
			}
		}
	}
	for _, g := range grids {
		b.Run(g.name, func(b *testing.B) {
			for range b.N {
				for k, r := range g.clues {
					if r != '0' {
						m.Unary(at{k / 9, k % 9, int(r - '1')})
					}
				}
				if err := cdcl.New().Solve(m, cdcl.DefaultChooser); err != nil {
					b.Fatal(err)
				}
				for v, x := range m.Variables() {
					want := int(answers[g.name][9*v.i+v.j]-'1') == v.n
					if x.Value() != want {
						b.Fatal("wrong answer")
					}
				}
				m.Reset()
			}
		})
	}
}
