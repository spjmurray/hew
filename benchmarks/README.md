# Benchmarks

Both are Go, and neither compares hew against Go. They measure what the
design's constraints buy when applied to Go code. See DESIGN §13.

- `micro/` — `go test -bench . -benchmem`. Context lookup versus a parameter,
  string-keyed permissions versus a bitset, reflective JSON versus
  validate-in-place.
- `sat/` — copy `go.mod.template` to `go.mod`, point it at go-sat and go-util,
  then `go test -run TestAgreement -v` (answers must agree) and
  `go test -bench .`. The trail solver deliberately uses go-sat's decision
  heuristic so that only the data structures differ.
