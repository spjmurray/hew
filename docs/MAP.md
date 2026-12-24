# Maps for hew: the plan

**Designed, not approved. Nothing here is implemented.** Figures were taken on
24 December 2026 with throwaway programs that are not in this repository: Xeon
2.1 GHz, 2 cores, gcc 13.3, rustc 1.100, z3 5.5.0. They are for choosing
between designs, not for `results.csv`. Step 1 makes them repeatable.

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

Find, insert, delete, growth and the change of hash are proved over any number
of `u64` keys: **443 obligations, none unproved, 7.5 s**. That is with a prover
altered only to treat the hash as an unknown function. Two versions that
mishandle the change of hash fail to prove, as did five broken in other ways.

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

- **k-nucleotide moves to `map`.** Its own table takes 4.89 s in the same race.
- **lru stays as it is.** On a `map` it takes 0.145 s against 0.116 s. Its table
  numbers its slots for it, which no map does.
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

Searching the whole structure, and inserting into a block, are proved: 173
obligations, 1.9 s. **Splitting a full block, deleting, and joining the parts
together are not.**

## Still trusted

- The hash: that it is a function, and in range.
- That the proof for one V holds for another. The code moves values and never
  looks inside.
- That the solver's contract says what the hew one does.

The fuzzers test the last two. They are not proofs.

## Steps

Each is pushed when the suite passes.

1. **Benchmark.** The rig in `benchmarks/map/`, recorded by `record.py`.
2. **The two cores** in `std/`, proved, with values. `ordered` first, since it
   has the most left to prove. Broken versions go in the suite.
3. **The language**: types, ownership, interpreter, prover. One program
   accepted and one refused for each operation, false programs in
   `tests/unsound/`, `fuzz.py` taught both. This one re-proves everything.
4. **The backend**: the cores compiled for each V, and `fuzzc.py` taught both,
   with every key forced into one row as one of its settings.
5. **One lookup, not three.** `if has(m, k) { m[k] .. }` then `keep` searches
   three times: 17.6 s on k-nucleotide against 10.8 s done once, on the strong
   hash. The backend remembers the last key's place.
6. **k-nucleotide onto `map`**, then guide, grammar, library, DESIGN §4 and §14.

It stops and comes back to Simon if the `ordered` core will not prove, if the
corpus takes more solver steps than its budget, or if anything must be trusted
that is not listed above.

## Rejected, for DESIGN §14

| | why |
|---|---|
| One type, its structure hidden | The two differ sevenfold in speed and in what they can answer. That is the author's choice to make |
| Trusted C | The proved one is close, and the trusted set only shrinks |
| Generics, to write them in `std/` | A caller's proof would still cost 60 times more |
| A B-tree | No faster than sorted blocks, twice the memory, harder to prove |
| One fixed hash | See the table above |
