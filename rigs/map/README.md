# Two maps, tried on our own benchmarks

`docs/MAP.md` proposes `map`, an unordered hash, and `ordered`, an ordered
tree. Neither exists. This races what they would compile to against what the
benchmarks do now:

    python3 rigs/map/run.py [--runs N] [NAME ...]

`results.txt` is the last full run. `versions.py` makes each version from the
benchmark as it stands.

- `ordered.hew` is `ordered`, **proved**. `replay.hew` drives it, is proved too,
  and the suite compares it with a model.
- `hashed.hew.in` is `map`, **not proved here**. Its core has been proved apart,
  by a prover altered to treat the hash as unknown.

**Discount these.** The races compile without asking for proof, since `map` has
none and the programs that use the types carry no contracts. Problems for the solver and the checker are random and not SATLIB's.
Not here: fannkuch, pidigits, binary-trees, reverse-complement and sudoku,
which look nothing up by key.
