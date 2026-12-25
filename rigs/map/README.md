# Two maps, tried on our own benchmarks

Our own benchmarks with `map` and `ordered` (DESIGN §12r), against what they did
without:

    python3 rigs/map/run.py [--runs N] [NAME ...]

`results.txt` is the last full run. `versions.py` makes each version from the
benchmark as it stands.

- `knucleotide_table.hew` is k-nucleotide as it was. It is on `map` now, proved.
- `replay.hew` and `replay_hashed.hew` drive what each type runs, in `core/`.
  They are proved, and the suite compares them with a model.

- `trees/` races `ordered` against Rust's `BTreeMap` and C++'s `std::map`.

**Discount these.** But for k-nucleotide the versions compile without being
proved, since they carry no contracts. Problems for the solver and the checker
are random and not SATLIB's.
Not here: fannkuch, pidigits, binary-trees, reverse-complement and sudoku,
which look nothing up by key.
