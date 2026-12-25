# Two maps, tried on our own benchmarks

`docs/MAP.md` proposes `map`, an unordered hash, and `ordered`, an ordered
tree. Neither exists. This races what they would compile to against what the
benchmarks do now:

    python3 rigs/map/run.py [--runs N] [NAME ...]

`results.txt` is the last full run. `versions.py` makes each version from the
benchmark as it stands.

- `ordered.hew` is `ordered`, **proved**. `replay.hew` drives it, is proved too,
  and the suite compares it with a model.
- `hashed.hew` is `map`, **proved**, and `replay_hashed.hew` drives it, likewise.

**Discount these.** The races compile without asking for proof, since the
programs that use the types carry no contracts. Problems for the solver and the checker are random and not SATLIB's.
Not here: fannkuch, pidigits, binary-trees, reverse-complement and sudoku,
which look nothing up by key.
