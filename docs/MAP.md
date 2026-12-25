# Maps for hew: the plan

**Designed. Neither type is in the language.** What both will run is written and
proved, in `rigs/map/hashed.hew` and `ordered.hew`. Figures were taken on 24 December 2026
with throwaway programs that are not in this repository, but for those of
`rigs/map/`, a day later: Xeon 2.1 GHz, 2 cores, gcc 13.3, rustc 1.100, z3 5.5.0. They are for choosing
between designs, not for `results.csv`.

## Decisions

1. **Two types, and the author picks.** `map<K, V>` is an unordered hash.
   `ordered<K, V>` is an ordered tree. Neither is hidden behind the other.
2. **Both are built in.** Their contracts are known to the prover.
3. **What runs is written in hew and proved.** No trusted C but the hash.
4. **`map` starts on a cheap hash and moves itself to a strong seeded one** when
   a row gets long.
5. **`ordered` is a tree two levels deep**: blocks of sorted keys, and a sorted
   list of blocks.
6. **No generics.** Neither needs them.

## Which to pick

| | `map` | `ordered` |
|---|---|---|
| pick it when | you only look keys up | you need order: lowest, next, in sequence |
| look up, 100,000 keys | 13 ns | 90 ns |
| look up, 4,000,000 keys | 38 ns | 317 ns |
| insert, 100,000 keys | 17 ns | 102 ns |
| delete and insert, 100,000 keys | 48 ns | 263 ns |
| `keys(m)` | in no promised order | ascending |
| lowest, or next above | not offered | one search |
| memory an entry | 26 bytes | 17 bytes |
| worst case | rests on the seed | does not depend on the keys |

Random `u64` keys, `u32` values, structures written in C.

## On our own benchmarks

Each against what it does now: time taken, as a share of today's. Less is
better. `rigs/map/run.py` does it, and `rigs/map/results.txt` has the seconds.

| | what it needs | `map` | `ordered` |
|---|---|---|---|
| k-nucleotide | counts by key | **0.95** | |
| lru, 1,000 entries | a key's slot | 1.34 | |
| lru, 1,000,000 entries | a key's slot | **0.55** | |
| lru, both sizes | and the oldest entry | | 5.1 and 2.5, with `map` |
| heapsort, 4,000,000 | everything in order | | 1.00, in 38 MB and not 92 |
| LRAT checker | a clause by number | 1.13 | |
| SAT solver, 250 variables | the most active | | 1.19 |
| SAT solver, 16,000 variables | the most active | | **0.21** |
| sparse array, well filled | a value by index | 1.38 | |
| sparse array, 1 in 100 used | a value by index | **0.06**, in 17 MB and not 1,177 | |

- **Neither does the other's job.** An `ordered` finds the most active variable
  among 16,000 five times faster than looking at them all. A `map` cannot
  answer that without listing every key.
- **A list indexed by number still wins where the numbers are dense**: the LRAT
  checker, the well-filled array. So does a scan of a few hundred.
- **Order that is only the order of arrival is a linked list's job.** An
  `ordered` of time stamps makes lru several times slower.
- heapsort has a million distinct numbers among its four, and `ordered` counts
  repeats. With none it would have four times as many keys to hold.
- fannkuch, pidigits, binary-trees, reverse-complement and sudoku look nothing
  up by key, and are left out.

Every version prints what the benchmark prints; the solver makes the same
search. Both types are the proved ones. SATLIB could not be reached, so the
problems are random ones, most of its shape.

## What an author sees

| both types | owes | gives |
|---|---|---|
| `let m: map<u32, Cell> = []` | | an empty one |
| `has(m, k)` | | is `k` held |
| `m[k]`, `m[k].f = v` | `has(m, k)` | its value |
| `m = keep(m, k, v)` | `k` is held, or there is room | `k` reads `v`, all else as before |
| `m = forget(m, k)` | | `k` is not held, all else as before |
| `len(m)` | | how many |
| `keys(m)` | | a `list<K>`: each key once |

| `ordered` only | owes | gives |
|---|---|---|
| `lowest(m)`, `highest(m)` | `len(m) > 0` | that key |
| `key_above(m, k)` | `k < highest(m)` | the least key greater than `k` |
| `key_below(m, k)` | `k > lowest(m)` | the greatest key less than `k` |

- `keys` of an `ordered` is ascending, and its contract says so. That of a
  `map` says only that each key is there once, so a proof cannot lean on an
  order. Asking a `map` for its `lowest` is a type error.
- A run must still give one answer everywhere. A `map` lists keys in the order
  its slots hold them, which no hash or seed affects. The interpreter does the same.
- K is any integer type. V is any plain type; a linear one is refused, since
  `forget` would lose it.
- Both are values, like a list. `m = keep(m, ..)` works in place, as
  `xs = append(xs, ..)` does.
- `all q in keys(m) :: ..` means "of every key held", and is how a
  specification speaks of a whole map.
- `keys` needs `clock.deadline`. The rest need nothing, as `append` does not.
- `==` is refused on both. The prover could not always agree with a run.
- A builtin hides any function of its name. `has`, `keep` and `keys` are each
  taken once, in Duke, and those are renamed.

## Why built in

Both types have the same contract but for order, so one set of figures serves. Two
functions, one that moves an entry to a new key and one that counts a
list, each proved both ways:

| solver steps | built in | library | |
|---|---|---|---|
| move an entry | 29,618 | 2,279,918 | 77 times |
| count a list | 100,792 | 6,324,572 | 63 times |
| lines of hew, both | 35 | 75 | |

The library's caller carries five facts about rows and links through every
contract and loop. The built-in's carries none, and its version of the first
function claims more: that no other entry changed. Two false claims were
refuted, each with a counterexample.

It takes no new proof rule. Each operation is a call with the contract above;
held keys and their values are the solver's own arrays. A first attempt that
defined them with quantifiers ran out of steps, so arrays it is.

## `map`: chained, with a hash that changes

Entries are numbered, and a new one goes on the front of its row, so links
always run from a higher number to a lower one. "Every entry can be reached" is
then a plain statement about numbers, with no recursion.

**All of it is proved**, in `rigs/map/hashed.hew`: `keep`, `forget` and `keys`, and
under them growing and changing the hash. `python3 interpreter/hewprove.py
rigs/map/hashed.hew` counts 808 obligations in 11 s, the dearest at two fifths of
the solver's limit. For any key at all: after `keep` it reads as before, unless
it is the one kept; after `forget` it is held as before, unless it is the one
forgotten; `keys` has it once if it is held and not otherwise. Each says what
becomes of the number held.

It needed one builtin, `scatter`, a hash of which a proof knows only that it is a
function and in range. Twelve broken versions were tried and none proves; the
suite keeps three, and runs 200,000 steps against a Python model, with keys that
make the hash change and keys that do not.

No single hash will do. A cheap one keeps neighbouring keys together, which
suits real data and fails on some patterns. A strong one is never bad and
costs a lot. So a `map` starts cheap, and the first time an insertion leaves
more than 16 in a row it picks the strong one and files everything again.

| | cheap | strong | changes itself |
|---|---|---|---|
| k-nucleotide, 25,000,000 | 4.15 s | 11.35 s | **4.07 s** |
| 105 awkward key sets, mean entries looked at | 4,838 | 1.5 | **1.7** |
| the same, worst | 16,385 | 1.5 | **8.5** |
| 40,000 keys chosen to collide | | 2.0 s | **1.2 ms** |

The strong hash's 2.0 s is with no seed, against keys chosen for it; those in
the last column were chosen for the cheap one. The seed, picked at start-up, is
what stops anyone choosing keys for the strong one. No program can see it. It
is not a cryptographic defence and is not claimed as one.

- **k-nucleotide moves to `map`**, which is 5% faster than its own table.
- **lru stays as it is.** At the published size, 1,000 entries, a `map` is 34%
  slower. At 1,000,000 it is nearly twice as fast.
- Compiled from hew, a chained table was 10% slower than the same in C at
  100,000 keys, and 30% to 70% on lookups at 4,000,000. Why is not
  established. It is the C backend's to fix.

## `ordered`: sorted blocks

| 100,000 entries, ns | insert | look up | delete and insert | `keys`, per key | bytes an entry |
|---|---|---|---|---|---|
| **sorted blocks of 128** | 102 | 90 | 263 | 1.1 | 17 |
| B-tree, 31 keys a node | 145 | 96 | 418 | 2.1 | 42 |
| Rust `BTreeMap` | 115 | 124 | 304 | 5 | |

At 4,000,000 a lookup is 317 ns against the B-tree's 388. Two levels is also
what makes it provable: "sorted within a block, and each block below the next"
has no recursion in it, where a B-tree's does.

**All of it is proved**, in `rigs/map/ordered.hew`: `keep`, `forget`, `keys`,
lowest, highest and the neighbours, and under them splitting, joining and
reusing blocks. `python3 interpreter/hewprove.py rigs/map/ordered.hew` counts
1,632 obligations in 17 s, the dearest at a fifth of the solver's limit, with
the prover as it is. No change to it was needed.

What it says is what a caller will be told. For any key at all: after `keep` it
reads as before, unless it is the one kept; after `forget` it is held as before,
unless it is the one forgotten; `keys` has it if and only if it is held.

Fourteen broken versions were tried and none proves; the suite keeps three. It
also runs 200,000 steps against a sorted list in Python, in a driver that is
itself proved, so nothing is taken on trust to compile it.

Two things it does not say:

- **How much room there is.** `keep` owes that there are fewer than 4294967294
  blocks, and `keys` fewer than 33554432. That fewer keys than a `u32` counts
  means as few blocks as that is a sum over blocks, and is not proved.
- **`len(m)`.** The number held is not counted yet.

## Still trusted

- `scatter`: that it is a function, and in range.
- That the proof for one V holds for another. The code moves values and never
  looks inside.
- That the solver's contract says what the hew one does.

The fuzzers test the last two. They are not proofs.

## Steps

Each is pushed when the suite passes.

1. **Benchmark.** Done: `rigs/map/`. It cannot go in `results.csv` until the
   types exist, since only what is proved is compiled there.
2. **The two cores**. Done: proved, with values, and broken versions in the suite.
   `ordered` still wants the two things above.
3. **The language**: types, ownership, interpreter, prover. One program
   accepted and one refused for each operation, false programs in
   `tests/unsound/`, `fuzz.py` taught both. This one re-proves everything.
4. **The backend**: the cores compiled for each V, and `fuzzc.py` taught both,
   with every key forced into one row as one of its settings.
5. **One lookup, not three.** `if has(m, k) { m[k] .. }` then `keep` searches
   three times: 17.6 s on k-nucleotide against 10.8 s done once, on the strong
   hash. The backend remembers the last key's place.
6. **k-nucleotide onto `map`**, then guide, grammar, library, DESIGN §4 and §14.

It stops and comes back to Simon if the corpus takes more solver steps than its budget, or if anything must be trusted
that is not listed above.

## Rejected, for DESIGN §14

| | why |
|---|---|
| One type, its structure hidden | The two differ sevenfold in speed and in what they can answer. That is the author's choice to make |
| Trusted C | The proved one is close, and the trusted set only shrinks |
| Generics, to write them in `std/` | A caller's proof would still cost 60 times more |
| A B-tree | No faster than sorted blocks, twice the memory, harder to prove |
| One fixed hash | See the table above |
