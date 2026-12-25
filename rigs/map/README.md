# Two maps, tried on our own benchmarks

`docs/MAP.md` proposes `map`, an unordered hash, and `ordered`, an ordered
tree. Neither exists. This races what they would compile to against what the
benchmarks do now:

    python3 rigs/map/run.py [--runs N] [NAME ...]

`results.txt` is the last full run. `versions.py` makes each version from the
benchmark as it stands. `hashed.hew.in` and `ordered.hew.in` are the types.

**Discount these.** They are compiled without being proved. The hash table's
core has been proved apart, with its hash unknown to the prover; `ordered` has
not been. Problems for the solver and the checker are random and not SATLIB's.
Not here: fannkuch, pidigits, binary-trees, reverse-complement and sudoku,
which look nothing up by key.
