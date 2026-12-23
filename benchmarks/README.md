# Benchmarks

`micro/` and `sat/` are Go, and neither compares hew against Go. They measure what the
design's constraints buy when applied to Go code. See DESIGN §13.

- `micro/` — `go test -bench . -benchmem`. Context lookup versus a parameter,
  string-keyed permissions versus a bitset, reflective JSON versus
  validate-in-place.
- `sat/` — copy `go.mod.template` to `go.mod`, point it at go-sat and go-util,
  then `go test -run TestAgreement -v` (answers must agree) and
  `go test -bench .`. The trail solver deliberately uses go-sat's decision
  heuristic so that only the data structures differ.
- `sudoku/` — a CDCL solver in hew, ported from `sat/trail.go`, against that
  and go-sat on four grids. Both ports must report the same conflict count.
  hew: `python3 interpreter/hewc.py benchmarks/sudoku/sudoku.hew sudoku OUT`,
  then `time OUT "[6,0,...]" REPS 0`; the last argument is 1 to guess false
  first, as go-sat now does. Go: a module as for `sat/`, but against go-sat's
  `main`, holding `trail.go` and `sudoku_test.go` only, then
  `go test -bench Sudoku`. It checks every answer, so it fails on a go-sat
  whose `clause.reset` does not clear `numDefined`.
- `fannkuch/` — hew itself, timed. Compiled:
  `python3 interpreter/hewc.py benchmarks/fannkuch/fannkuch.hew fannkuch /tmp/hk && time /tmp/hk 10 3628800`,
  against `/tmp/fk 10` below. The same algorithm, line for line, in hew,
  C and Python. Interpreted, from the repo root:
  `time python3 interpreter/hew.py run benchmarks/fannkuch/fannkuch.hew fannkuch 8 40320`,
  against `gcc -O3 -march=native -o /tmp/fk benchmarks/fannkuch/fannkuch.c && time /tmp/fk 8`
  and `time python3 benchmarks/fannkuch/fannkuch.py 8`. hew's second argument is
  n factorial; `even - odd` must equal the checksum the others print.
