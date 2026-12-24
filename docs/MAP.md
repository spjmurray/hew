# A map for hew: the plan

**Designed, not approved. Nothing here is implemented.** Figures were taken on
24 December 2026 with throwaway programs that are not in this repository: Xeon
2.1 GHz, 2 cores, gcc 13.3, rustc 1.100, z3 5.5.0. They are for choosing
between designs, not for `results.csv`. Step 1 makes them repeatable.

## Decisions

1. **`map<K, V>` is built in.** Its contract is known to the prover.
2. **What runs is written in hew and proved.** No trusted C but the hash.
3. **It is a chained hash table**, not a B-tree.
4. **The hash is strong and seeded**, and the prover knows only that it is a
   function giving a row in range.
5. **`keys(m)` sorts when asked.** No order is kept.
6. **No generics.** The map does not need them.

## What an author sees

| | owes | gives |
|---|---|---|
| `let m: map<u32, Cell> = []` | | an empty map |
| `has(m, k)` | | is `k` held |
| `m[k]`, `m[k].f = v` | `has(m, k)` | its value |
| `m = keep(m, k, v)` | `k` is held, or there is room | `k` reads `v`, all else as before |
| `m = forget(m, k)` | | `k` is not held, all else as before |
| `len(m)` | | how many |
| `keys(m)` | | a `list<K>`: each key once, ascending |

- K is any integer type. V is any plain type; a linear one is refused, since
  `forget` would lose it.
- A map is a value, like a list. `m = keep(m, ..)` works in place, as
  `xs = append(xs, ..)` does.
- `all q in keys(m) :: ..` means "of every key held", and is how a
  specification speaks of a whole map. In code, `keys` is the only way through.
- `keys` needs `clock.deadline`. The rest need nothing, as `append` does not.
- `==` on maps is refused. The prover could not always agree with a run.
- A builtin hides any function of its name, and `put` is taken 17 times over.
  `has`, `keep` and `keys` are each taken once, in Duke, and those are renamed.

## Why built in

Two functions, one that moves an entry to a new key and one that counts a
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

## Why proved, not trusted C

It can be done, and it costs little. Find, insert, delete and growth are
proved over any number of `u64` keys: **424 obligations, none unproved, about
6 s**, in 303 lines, by a prover altered only to treat the hash as unknown. Five broken versions all failed to prove.

The idea that made it easy: entries are numbered, and a new one goes on the
front of its row, so links always run from a higher number to a lower one.
"Every entry can be reached" is then a plain statement about numbers. No
recursion, and a walk ends because the number falls.

The same structure compiled from hew and written by hand in C, ns an operation:

| | hew | C |
|---|---|---|
| look up, 100,000 keys | 18.6 | 17.0 |
| look up, 4,000,000 keys | 68 to 69 | 41 to 53 |
| delete and insert, 100,000 keys | 24.4 | 19.0 |
| delete and insert, 4,000,000 keys | 75 to 114 | 62 to 70 |

So 10% on a table that fits in cache and 30% to 70% on lookups in one that
does not. Why is not established. It is the C backend's to fix, and every
program would gain.

**Still trusted:** the hash, that it is a function and in range; that the
proof for one V holds for another, since the code moves values and never looks
inside; and that the solver's contract says what the hew one does. The fuzzers
test the last two. They are not proofs.

## Why chained

Random `u64` keys and `u32` values, ns an operation, all with the same hash.
These are C, to compare layouts and nothing else:

| 100,000 entries | insert | look up | delete and insert | `keys`, per key | bytes an entry |
|---|---|---|---|---|---|
| **chained** | 20 | 14 | 56 | 17 | 26 |
| open, separate entries | 20 | 14 | 74 | 17 | 32 |
| open, entries in the table | 33 | 10 | 69 | 26 | 42 |
| rows, as `lru/table.hew` | 94 | 25 | 99 | 18 | 86 |
| B-tree, 31 keys a node | 140 | 93 | 382 | 2 | 42 |
| Rust `HashMap`, its own hash | 26 | 20 | 73 | 16 | |
| Rust `HashMap`, Fx hash | 16 | 6 | 37 | 16 | |
| Rust `BTreeMap` | 115 | 124 | 304 | 5 | |

- At 4,000,000 entries a chained lookup is 41 ns and a B-tree's 342.
- `lru/table.hew` is proved already, but each row is an allocation of its own.
- The proved version also stores each entry's row: 4 bytes more than shown.
- A B-tree wins only at `keys`: overall, only where there is less than one
  lookup for every five keys listed.
- The open table with entries inside looks up faster, and is the dearest to
  insert into. Its deletion shuffles entries along, and was not proved.
- One core serves every K, as `u64`. A signed key is shifted, keeping its order.

## The hash is where the cost is

k-nucleotide, 25,000,000, with its table replaced:

| | its own cheap hash | the strong hash |
|---|---|---|
| its open table | 4.33 s | 8.64 s |
| chained, proved core | 4.15 s | 11.08 s |

The hash costs 2.7 times. The layout costs nothing with the cheap hash and 28%
with the strong one. These keys are small and dense, and a cheap hash keeps
neighbours together. But over 105 regular key sets, the entries looked at to
find a key, chained:

| | mean | worst |
|---|---|---|
| low bits, as `lru` | 5,931 | 16,385 |
| k-nucleotide's | 4,838 | 16,385 |
| best cheap one found | 3.8 | 65 |
| the strong one | 1.5 | 1.5 |

Rust makes the same choice. The same counting takes 12.0 s with its default
hash, 3.4 s with Fx and 50 s with `BTreeMap`.

**The seed is for hostile keys.** With a fixed hash, 40,000 chosen keys take
2.0 s to insert, and it grows as the square; a B-tree takes 5 ms. hew is meant
to serve networks. A seed picked at start-up means the keys cannot be chosen
in advance. No program can see it, because no order can be seen. It is not a
cryptographic defence and is not claimed as one. The figures here are without
it; it adds one operation.

The prover must not see inside the hash. With its arithmetic visible the proof
did not finish in 8 minutes; hidden, it takes 6 s. It also means the hash can
be changed later without touching a proof.

**k-nucleotide and lru keep their own tables.** They know their keys. The map
is for programs that do not.

## Steps

Each is pushed when the suite passes.

1. **Benchmark.** The rig in `benchmarks/map/`, recorded by `record.py`.
2. **The core**, `std/map.hew`: the proved table, plus values and `keys`.
   Its broken versions go in the suite.
3. **The language**: types, ownership, interpreter, prover. One program
   accepted and one refused for each operation, false programs in
   `tests/unsound/`, `fuzz.py` taught maps. This one re-proves everything.
4. **The backend**: the core compiled for each V, `fuzzc.py` taught maps, with
   a hash that puts every key in one row as one of its settings.
5. **One lookup, not three.** `if has(m, k) { m[k] .. }` then `keep` walks the
   row three times: 17.6 s on k-nucleotide against 10.8 s when done once. The
   backend remembers the last key's place.
6. **Guide, grammar, library, DESIGN §4 and §14.**

It stops and comes back to Simon if the corpus takes more solver steps than
its budget, or if step 2 needs anything trusted that is not listed above.

## Not yet shown

- **`keys` is not proved.** Its order needs a proved sort. `vacid/heap.hew`
  has one, recorded at about 270 ns a key for 4,000,000, against 54 to 79 for the C
  radix sort timed here. The plan is a merge sort, with that to fall back on.
- **Values were not in the proved core**, only keys. They follow slot numbers,
  so little is expected of it.
- Growth stops the program while it re-files every entry. Not measured alone.

## Rejected, for DESIGN §14

| | why |
|---|---|
| A map in trusted C | The proved one is close, and the trusted set only shrinks |
| Generics, to write it in `std/` | A caller's proof would still cost 60 times more |
| A B-tree | 7 to 8 times slower to look up; hostile keys are the seed's job |
| The compiler choosing between two | Two cores to prove, and no figure here asks for it |
| Looping over a map directly | Shows an order, which would fix the structure and the seed |
