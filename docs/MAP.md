# Maps for hew: the evidence

**Implemented.** GUIDE §6 is how to use them, and DESIGN §12r what they are and
what is trusted. This is why they are as they are. Figures were taken on 24 December 2026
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

Random `u64` keys, `u32` values, structures written in C. A `map` had as many rows
as entries then. It has twice as many now, about 6 bytes more an entry: on an
i7-1270P k-nucleotide took 4.93 s and not 5.72, and the exchange 0.79 and not
0.84. Four times as many took 4.46 s and 0.79, but put the exchange's peak up by
up to 63%, and twice by up to 18%.

## On our own benchmarks

Each against what it does now: time taken, as a share of today's. Less is
better. `rigs/map/run.py` does it, and `rigs/map/results.txt` has the seconds.

| | what it needs | `map` | `ordered` |
|---|---|---|---|
| k-nucleotide | counts by key | **0.94** | |
| lru, 1,000 entries | a key's slot | 1.37 | |
| lru, 1,000,000 entries | a key's slot | **0.52** | |
| lru, both sizes | and the oldest entry | | 5.1 and 2.5, with `map` |
| heapsort, 4,000,000 | everything in order | | 1.15, in 50 MB and not 92 |
| LRAT checker | a clause by number | 1.16 | |
| SAT solver, 250 variables | the most active | | 1.19 |
| SAT solver, 16,000 variables | the most active | | **0.26** |
| sparse array, well filled | a value by index | 1.39 | |
| sparse array, 1 in 100 used | a value by index | **0.08**, in 17 MB and not 605 | |

- **Neither does the other's job.** An `ordered` finds the most active variable
  among 16,000 four times faster than looking at them all. A `map` cannot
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

**All of it is proved**, in `core/hashed.hew`: `keep`, `forget` and `keys`, and
under them growing and changing the hash. `python3 interpreter/hewprove.py
core/hashed.hew` counts 683 obligations in 10 s. For any key at all: after `keep` it reads as before, unless
it is the one kept; after `forget` it is held as before, unless it is the one
forgotten; `keys` has it once if it is held and not otherwise. Each says what
becomes of the number held.

An entry says which row it is in, which every clause leans on and no code reads. So
`hewcore.py` leaves it out of what is compiled, and an entry with a `u64` key and a
`u32` value takes 20 bytes with its place in a row, not 24: the exchange's second engine
went from 103 MB to 95 on a million prices, at the same speed.

It needed one builtin, `scatter`, a hash of which a proof knows only that it is a
function and in range. Both types also led to a mend in the prover, which took
an `if` a side at a time when it had changed a record and not when it had changed
a list. Twelve broken versions were tried and none proves; the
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

- **k-nucleotide is on `map`**, and lost its table and its one way to fail.
- **lru stays as it is.** At the published size, 1,000 entries, a `map` is 37%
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

**All of it is proved**, in `core/ordered.hew`: `keep`, `forget`, `keys`,
lowest, highest and the neighbours, and under them splitting, joining and
reusing blocks. `python3 interpreter/hewprove.py core/ordered.hew` counts
1,438 obligations.

**Where its time goes**, at 3,000,000 scattered `u32` keys, by timers around each
step: half is searching inside a block, which is waiting for memory, and under a
tenth is moving the list of blocks up and down for a split or an empty one. So a
third level would not pay. Two things did, on filling it, looking up every key
and removing every key (`ns` a key for all three, i7-1270P):

| | ns | MB |
|---|---|---|
| as it was | 840 | 68 |
| a `u32` key is held as one, and not as a `u64` | 630 | 35 |
| and an insertion searches once, not twice | 550 | 35 |

A block is `128` items in its type, so the compiler keeps them in the block and all the
blocks in one list, and a search does not wait for a pointer first. That is 5% of the
exchange's first engine on a million prices. Comparing the last 8 to 128 keys all at
once, or a list of every 64th block, saved nothing.

Against Rust's `BTreeMap` and C++'s `std::map`, a red-black tree, with 3,000,000
scattered keys looked up and removed in another order than they went in, held at
2.2 GHz, 27 December 2026:

| ns a key | insert | look up | remove | all, s | MB |
|---|---|---|---|---|---|
| `ordered` | 398 | 233 | 363 | 2.98 | 36 |
| `BTreeMap` | 348 | 406 | 412 | 3.50 | 49 |
| `std::map` | 944 | 1,112 | 1,095 | 9.45 | 140 |

Neither of its searches guesses which half to look in: see
[`benchmarks/README.md`](../benchmarks/README.md). Before that, at full clock,
`BTreeMap` was a little ahead at 1,000,000. **Keys in a regular pattern turn it
round**: with `i * 2654435761`, used in the order they went in, `std::map` took
0.77 s, `BTreeMap` 1.32 and `ordered` 1.66, also before. `rigs/map/trees/run.py` does the
scattered ones.

The other figures here are from before, with `u64` keys. Holding keys apart from
their values would make the search a fifth quicker again, by a sketch in C, and
make reading a value another wait for memory. It was not tried.

What it says is what a caller will be told. For any key at all: after `keep` it
reads as before, unless it is the one kept; after `forget` it is held as before,
unless it is the one forgotten; `keys` has it if and only if it is held.

Fourteen broken versions were tried and none proves; the suite keeps three. It
also runs 200,000 steps against a sorted list in Python, in a driver that is
itself proved, so nothing is taken on trust to compile it.

One thing it does not say is **how much room there is**. `keep` owes that there are fewer than 4294967294
  blocks, and `keys` fewer than 33554432. That fewer keys than a `u32` counts
  means as few blocks as that is a sum over blocks, and is not proved. The
compiled code asks.
