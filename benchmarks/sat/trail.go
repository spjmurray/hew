package satbench

// A MiniSat-shaped CDCL: solver owns everything, children named by index.
// This is the architecture hew's ownership rules force — no observer graph,
// no per-clause cached state, status derived from the trail via watches.
//
// Decision heuristic deliberately matched to go-sat's DefaultChooser: first
// unassigned variable, value true. We are comparing data structures only.

type Lit int32 // 2*v for positive, 2*v+1 for negative

func mkLit(v int, neg bool) Lit {
	if neg {
		return Lit(2*v + 1)
	}
	return Lit(2 * v)
}
func (l Lit) v() int    { return int(l) >> 1 }
func (l Lit) neg() bool { return l&1 == 1 }
func (l Lit) not() Lit  { return l ^ 1 }

const undef int8 = -1

type Solver struct {
	nvars     int
	clauses   [][]Lit
	watches   [][]int32 // per literal: clause indices watching it
	value     []int8    // per var: 0 false, 1 true, -1 unassigned
	level     []int32
	reason    []int32
	trail     []Lit
	lim       []int32
	qhead     int
	seen      []bool
	conflicts int
	phase     bool // the value guessed first is !phase
}

func New(nvars int) *Solver {
	s := &Solver{
		nvars:   nvars,
		watches: make([][]int32, 2*nvars),
		value:   make([]int8, nvars),
		level:   make([]int32, nvars),
		reason:  make([]int32, nvars),
		seen:    make([]bool, nvars),
	}
	for i := range s.value {
		s.value[i] = undef
		s.reason[i] = -1
	}
	return s
}

func (s *Solver) litValue(l Lit) int8 {
	x := s.value[l.v()]
	if x == undef {
		return undef
	}
	if l.neg() {
		return 1 - x
	}
	return x
}

func (s *Solver) AddClause(lits []Lit) bool {
	c := append([]Lit(nil), lits...)
	if len(c) == 1 {
		if s.litValue(c[0]) == 0 {
			return false
		}
		if s.litValue(c[0]) == undef {
			s.assign(c[0], -1)
		}
		return true
	}
	idx := int32(len(s.clauses))
	s.clauses = append(s.clauses, c)
	s.watches[c[0].not()] = append(s.watches[c[0].not()], idx)
	s.watches[c[1].not()] = append(s.watches[c[1].not()], idx)
	return true
}

func (s *Solver) assign(l Lit, reason int32) {
	v := l.v()
	if l.neg() {
		s.value[v] = 0
	} else {
		s.value[v] = 1
	}
	s.level[v] = int32(len(s.lim))
	s.reason[v] = reason
	s.trail = append(s.trail, l)
}

// propagate returns the conflicting clause index, or -1.
func (s *Solver) propagate() int32 {
	for s.qhead < len(s.trail) {
		p := s.trail[s.qhead]
		s.qhead++
		ws := s.watches[p]
		j := 0
		for i := 0; i < len(ws); i++ {
			ci := ws[i]
			c := s.clauses[ci]
			if c[0].not() == p {
				c[0], c[1] = c[1], c[0]
			}
			if s.litValue(c[0]) == 1 {
				ws[j] = ci
				j++
				continue
			}
			found := false
			for k := 2; k < len(c); k++ {
				if s.litValue(c[k]) != 0 {
					c[1], c[k] = c[k], c[1]
					s.watches[c[1].not()] = append(s.watches[c[1].not()], ci)
					found = true
					break
				}
			}
			if found {
				continue
			}
			ws[j] = ci
			j++
			if s.litValue(c[0]) == 0 {
				for ; i+1 < len(ws); i++ {
					ws[j] = ws[i+1]
					j++
				}
				s.watches[p] = ws[:j]
				s.qhead = len(s.trail)
				return ci
			}
			s.assign(c[0], ci)
		}
		s.watches[p] = ws[:j]
	}
	return -1
}

func (s *Solver) analyse(conflict int32) ([]Lit, int32) {
	learned := []Lit{0}
	counter := 0
	var p Lit = -1
	idx := len(s.trail) - 1
	ci := conflict

	for {
		c := s.clauses[ci]
		start := 0
		if p != -1 {
			start = 1
		}
		for k := start; k < len(c); k++ {
			q := c[k]
			if s.seen[q.v()] || s.level[q.v()] == 0 {
				continue
			}
			s.seen[q.v()] = true
			if int(s.level[q.v()]) >= len(s.lim) {
				counter++
			} else {
				learned = append(learned, q)
			}
		}
		for !s.seen[s.trail[idx].v()] {
			idx--
		}
		p = s.trail[idx]
		s.seen[p.v()] = false
		counter--
		idx--
		if counter <= 0 {
			break
		}
		ci = s.reason[p.v()]
	}
	learned[0] = p.not()

	var bt int32
	if len(learned) > 1 {
		best := 1
		for k := 2; k < len(learned); k++ {
			if s.level[learned[k].v()] > s.level[learned[best].v()] {
				best = k
			}
		}
		learned[1], learned[best] = learned[best], learned[1]
		bt = s.level[learned[1].v()]
	}
	for _, l := range learned {
		s.seen[l.v()] = false
	}
	return learned, bt
}

func (s *Solver) backjump(to int32) {
	if int(to) >= len(s.lim) {
		return
	}
	start := int(s.lim[to])
	for i := len(s.trail) - 1; i >= start; i-- {
		s.value[s.trail[i].v()] = undef
	}
	s.trail = s.trail[:start]
	s.lim = s.lim[:to]
	s.qhead = len(s.trail)
}

func (s *Solver) decide() bool {
	for v := 0; v < s.nvars; v++ {
		if s.value[v] == undef {
			s.lim = append(s.lim, int32(len(s.trail)))
			s.assign(mkLit(v, s.phase), -1) // true by default, as go-sat 0.4.1 did
			return true
		}
	}
	return false
}

// Solve returns true if satisfiable.
func (s *Solver) Solve() bool {
	for {
		if conflict := s.propagate(); conflict >= 0 {
			if len(s.lim) == 0 {
				return false
			}
			s.conflicts++
			learned, bt := s.analyse(conflict)
			s.backjump(bt)
			if len(learned) == 1 {
				s.assign(learned[0], -1)
			} else {
				idx := int32(len(s.clauses))
				s.clauses = append(s.clauses, learned)
				s.watches[learned[0].not()] = append(s.watches[learned[0].not()], idx)
				s.watches[learned[1].not()] = append(s.watches[learned[1].not()], idx)
				s.assign(learned[0], idx)
			}
			continue
		}
		if !s.decide() {
			return true
		}
	}
}
