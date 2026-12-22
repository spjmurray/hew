package satbench

import (
	"fmt"
	"math/rand"
	"testing"
	"time"

	"github.com/spjmurray/go-sat/pkg/cdcl"
)

type clause []struct {
	v   int
	neg bool
}

func randCNF(r *rand.Rand, n int, ratio float64) []clause {
	m := int(float64(n) * ratio)
	out := make([]clause, 0, m)
	for len(out) < m {
		seen := map[int]bool{}
		var c clause
		for len(c) < 3 {
			v := r.Intn(n)
			if seen[v] {
				continue
			}
			seen[v] = true
			c = append(c, struct {
				v   int
				neg bool
			}{v, r.Intn(2) == 0})
		}
		out = append(out, c)
	}
	return out
}

func runTrail(n int, cs []clause) bool {
	s := New(n)
	for _, c := range cs {
		ls := make([]Lit, len(c))
		for i, l := range c {
			ls[i] = mkLit(l.v, l.neg)
		}
		if !s.AddClause(ls) {
			return false
		}
	}
	return s.Solve()
}

func runPubSub(n int, cs []clause) bool {
	m := cdcl.NewModel[int]()
	for v := range n {
		m.Literal(v)
	}
	for _, c := range cs {
		ls := make([]*cdcl.Literal, len(c))
		for i, l := range c {
			if l.neg {
				ls[i] = m.NegatedLiteral(l.v)
			} else {
				ls[i] = m.Literal(l.v)
			}
		}
		m.Clause(ls...)
	}
	s := cdcl.New()
	return s.Solve(m, cdcl.DefaultChooser) == nil
}

// agreement first: a fast wrong answer is worth nothing
func TestAgreement(t *testing.T) {
	r := rand.New(rand.NewSource(11))
	var agree, disagree, sat int
	for i := 0; i < 400; i++ {
		n := 12 + r.Intn(14)
		cs := randCNF(r, n, 4.26)
		a, b := runTrail(n, cs), runPubSub(n, cs)
		if a == b {
			agree++
		} else {
			disagree++
			if disagree <= 3 {
				t.Errorf("disagreement n=%d: trail=%v pubsub=%v", n, a, b)
			}
		}
		if a {
			sat++
		}
	}
	t.Logf("agree=%d disagree=%d (satisfiable=%d of 400)", agree, disagree, sat)
}

func bench(b *testing.B, n int, fn func(int, []clause) bool) {
	r := rand.New(rand.NewSource(int64(n)))
	inst := make([][]clause, 20)
	for i := range inst {
		inst[i] = randCNF(r, n, 4.26)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		fn(n, inst[i%len(inst)])
	}
}

func BenchmarkTrail_n40(b *testing.B)  { bench(b, 40, runTrail) }
func BenchmarkPubSub_n40(b *testing.B) { bench(b, 40, runPubSub) }
func BenchmarkTrail_n60(b *testing.B)  { bench(b, 60, runTrail) }
func BenchmarkPubSub_n60(b *testing.B) { bench(b, 60, runPubSub) }
func BenchmarkTrail_n80(b *testing.B)  { bench(b, 80, runTrail) }
func BenchmarkPubSub_n80(b *testing.B) { bench(b, 80, runPubSub) }

// scaling: where does each stop being usable?
func TestScaling(t *testing.T) {
	if testing.Short() {
		t.Skip()
	}
	fmt.Printf("%6s %14s %14s %8s\n", "n", "trail", "pub/sub", "ratio")
	for _, n := range []int{20, 40, 60, 80, 100, 120, 150} {
		r := rand.New(rand.NewSource(int64(n)))
		cs := randCNF(r, n, 4.26)

		t0 := time.Now()
		runTrail(n, cs)
		dt := time.Since(t0)

		t1 := time.Now()
		done := make(chan bool, 1)
		go func() { done <- runPubSub(n, cs) }()
		var dp time.Duration
		select {
		case <-done:
			dp = time.Since(t1)
		case <-time.After(60 * time.Second):
			fmt.Printf("%6d %14s %14s %8s\n", n, dt.Round(time.Microsecond), ">60s", "-")
			continue
		}
		fmt.Printf("%6d %14s %14s %8.1fx\n", n,
			dt.Round(time.Microsecond), dp.Round(time.Microsecond),
			float64(dp)/float64(dt))
	}
}
