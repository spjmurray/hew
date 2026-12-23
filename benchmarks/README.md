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
- `fannkuch/` — hew itself, timed. The same algorithm, line for line, in hew,
  C and Python. From the repo root:
  `time python3 interpreter/hew.py run benchmarks/fannkuch/fannkuch.hew fannkuch 8 40320`,
  against `gcc -O3 -march=native -o /tmp/fk benchmarks/fannkuch/fannkuch.c && time /tmp/fk 8`
  and `time python3 benchmarks/fannkuch/fannkuch.py 8`. hew's second argument is
  n factorial; `even - odd` must equal the checksum the others print.
