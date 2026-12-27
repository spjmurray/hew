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
- `sudoku/` — a CDCL solver in hew, ported from `sat/trail.go`, against that
  and go-sat on four grids. Both ports must report the same conflict count.
  hew: `python3 interpreter/hewc.py benchmarks/sudoku/sudoku.hew sudoku OUT`,
  then `time OUT "[6,0,...]" REPS 0`; the last argument is 1 to guess false
  first, as go-sat now does. Go: a module as for `sat/`, but against go-sat's
  `main`, holding `trail.go` and `sudoku_test.go` only, then
  `go test -bench Sudoku`. It checks every answer, so it fails on a go-sat
  whose `clause.reset` does not clear `numDefined`.
  By hand at 5a82de4, i7-1270P at 2.2 GHz, best of three, ms a grid, with the
  same conflicts in both on all eight:

  | | conflicts | hew | Go, `trail.go` |
  |---|---|---|---|
  | inkala, false first | 999 | 15.51 | 15.31 |
  | nugget, true first | 624 | 9.71 | 9.56 |
  | nugget, false first | 154 | 1.66 | 1.60 |
  | inkala, true first | 93 | 1.03 | 0.95 |
  | escargot, true first | 60 | 0.91 | 0.83 |
  | escargot, false first | 39 | 0.65 | 0.59 |
  | gosat, true first | 3 | 0.144 | 0.113 |
  | gosat, false first | 2 | 0.153 | 0.120 |
- `fannkuch/` — hew itself, timed. Compiled:
  `python3 interpreter/hewc.py benchmarks/fannkuch/fannkuch.hew fannkuch /tmp/hk && time /tmp/hk 10 3628800`,
  against `/tmp/fk 10` below. The same algorithm, line for line, in hew,
  C and Python. Interpreted, from the repo root:
  `time python3 interpreter/hew.py run benchmarks/fannkuch/fannkuch.hew fannkuch 8 40320`,
  against `gcc -O3 -march=native -o /tmp/fk benchmarks/fannkuch/fannkuch.c && time /tmp/fk 8`
  and `time python3 benchmarks/fannkuch/fannkuch.py 8`. hew's second argument is
  n factorial; `even - odd` must equal the checksum the others print.

- `satlib/` — a DIMACS CDCL solver in hew, against MiniSat over SATLIB's
  `UF250.1065.100` and `UUF250.1065.100`, taken from `benchmarks/` in
  `msakai/toysolver`. MiniSat is `minisat` from `--rivals DIR`, built
  from `agurfinkel/minisat` with `g++ -O3 -march=native -DNDEBUG`; instances
  from `--satlib DIR`. A row is the total for 100 instances, one stopped at
  10 s counting as 10 s, so a total with any stopped is a floor. It compares
  solvers and not languages: MiniSat keeps its variables in a heap, minimises
  more deeply and forgets by another rule. `satlib.hew` can write an LRAT proof as it goes.
  `checked.hew` is the same solver with that on: it says UNSATISFIABLE only
  when `lrat/lrat.hew` has accepted the proof, UNKNOWN otherwise, and prints
  the proof after the answer. It is a row of its own. The solver, its reading
  of the file and its proof are then not trusted for UNSATISFIABLE; what
  `lrat.hew` trusts still is.
- `vacid/` — the sparse array and the binary heap of VACID-0 in hew, proved:
  see below. `sparse.hew` and `heap.hew` are the structures and the paper's
  harnesses; `replay.hew` and `heapsort.hew` drive them, and the suite
  compares those with Python.
- `lrat/` — an LRAT proof checker in hew, proved: see below.

## The record

**After any change to the compiler**, `python3 benchmarks/regress.py REV` times ten of
these as REV built them and as this tree does, in a minute or two, and says which are slower.
It keeps nothing, and will not start on a busy machine. `examples/duke/fps.py` does the same for a game.

`results.csv` is every figure taken, appended by `record.py` and never
edited. `python3 benchmarks/record.py --show` prints hew's newest for
each benchmark beside each rival's best; `--rivals DIR` takes more. Compare one
machine with itself, turbo off, where a program that has not changed still moves
by up to 5%, and a short one by 10%. A laptop slows as it warms, so turn turbo
off first and keep to the fast cores:

    echo 1 | sudo tee /sys/devices/system/cpu/intel_pstate/no_turbo
    taskset -c 0-7 python3 benchmarks/record.py --rivals DIR

- `revcomp/`, `knucleotide/` — reverse-complement and k-nucleotide, as
  whole programs reading standard input.
- `pidigits/` — the digits of pi, as a whole program reading how many from
  standard input. Safety is proved, the digits are not: they are compared
  with the game's sample in the suite, and `record.py` holds the hash of
  10,000 that matched `one-million.txt` in `eneko/Pi`.
- `lru/` — a cache that throws out what was used longest ago, reading a size
  and a count from standard input: see below. The rivals are `0-unsafe.rs`,
  `1.rs`, `2.rs`, `3.rs` and `3.go` in `bench/algorithm/lru` of the second
  repository below.
- `binarytrees/` — binary-trees, as a whole program reading the depth from
  standard input. `binarytrees.c` is the same program in C, one `malloc` a
  node: `gcc -O3 -march=native -o DIR/bt_c benchmarks/binarytrees/binarytrees.c`.
  The rest are from the two repositories below: `3.rs`, `4.rs` (crate
  `static-rc`), `5.rs`, `1.go`, `2.go` and `2.c` in `bench/algorithm/binarytrees`
  as `bt_hanabi_rust3` and so on, and `binarytrees.N` in the 2011 archive as
  `bt_2011_gccN` and `bt_2011_gppN`. The pools need `libapr1-dev` or
  `libboost-dev`; those with threads, `-fopenmp` or `-pthread`.
- In that table **only the unlabelled rows are like for like**: one
  allocation a node, one thread. A pool is what the rules forbid. The 2011
  rules built each tree twice, so those do double the work. Go is garbage
  collected, and its collector runs on other threads even in the entry with
  none of its own.
- Rivals named `2011` are from the site's own archive, in
  `kragen/shootout`, `website/websites/u64q/code/`, with the HTML removed.
  The k-nucleotide ones are `1.c`, `8.rs` and `7.go` in
  `hanabi1224/Programming-Language-Benchmarks`, and the pidigits ones
  `1.rs`, `2.rs` and `8.go`. The C pidigits need `-lgmp`. All built with
  `-O3 -march=native`, or the equivalent.
- The 2011 entries are old. Today's best use SIMD and are faster, so
  beating these is a floor and not the claim.

- `exchange/` — a matching engine for one stock, in hew, C, Rust and Go: see
  [`exchange/README.md`](exchange/README.md). The rivals are ours, built by `exchange/entries/build.sh DIR`.

### Where the time goes

What to look at first, and why it is believed:

- **k-nucleotide**: looking frames up in its `map` dominates. It had a table of
  its own, which is kept in `rigs/map/` and raced there.
- **fannkuch**: the back-edge poll; build with `-DHEW_NO_SAFEPOINT` to see
  its share.
- **satlib**: hew's engine is as quick as MiniSat's, and the two search
  differently. On two of uuf250 it looks at 36 million watches a second to
  MiniSat's 27, and visits 14 to 15 million clauses to its 15.5. It keeps more
  learnt clauses, so a conflict costs it about three times as much, and it needs a
  fifth to two fifths as many. Two things did not help: the literals of a clause
  beside its header, and forgetting more. Propagation is about 80%, by `gprof` with `-fno-inline` on one
  `uuf250` (it shows `lit_val` as `L18_copy`); the linear scan for the next
  variable is about 7%, so it has no heap yet.
- **pidigits**: not a comparison of bignum libraries. The steps are the
  game's, but hew does a term in one pass over all three numbers and reads
  a digit from the top limbs, where the rivals make a library call per
  operation and divide in full. What hew costs over C here is unmeasured:
  that needs a line-for-line C version, as fannkuch has.
- **binary-trees**: `malloc` and `free` are about 64% of the instructions at
  depth 14, by `valgrind --tool=callgrind`. The rest is the walk (12%),
  freeing's own list (9%) and building (8%).
  hew led our C by 8% on a Xeon and trails it by 11% on an i7-1270P, with a
  newer gcc and glibc: do not read either as the language alone. It freed a
  node before its children then, where C frees children first, which suited the
  older glibc better. It frees them first now.
  With `-DHEW_POOL` it takes 7.6 s in 130 MB: the row `hew, pool`.
- **heapsort**: was the back-edge poll, by the look of it: 2.70 s with, 1.05 s
  without. It was not the poll, which is predicted and free. With it there,
  gcc made `if cells[k].v < x { k } else { 0 }` a conditional move, so each
  level's load waited for the last instead of being guessed at. `hewc.py`
  now keeps a branch where a choice on loaded data gives an index its value;
  `-DHEW_NO_STEER` turns that off. Turning conversion off for everything
  (`-fno-if-conversion`) slowed the SAT solver by half. On x86 only: a POWER
  core can undo a branch over a single instruction by itself. What the
  processor does is inferred from timings and the instructions, not counted.
  Which child is less is a coin toss, so there a branch is lost half the time:
  in C, twice as slow as a conditional move while the heap is in cache, and
  faster once it is not. Fetching two levels on beats both, at every size
  tried and for items of 8 to 64 bytes, so that is what `hewc.py` does where
  one choice between neighbours leads to the next: 1.47 s to 1.30, and a third
  off at 100,000.
- **exchange**: hew's took 0.76 s and the quicker C 0.57, and is level now.
  Nearly all of it was one thing, which timings never showed and the
  processor's counters did at once (`perf stat`): 607 million stores to that
  C's 226, and 280 million cycles waiting for room to make another, to its 3.
  The book is one record in `main`. gcc held its 35 fields apart, and put all
  of them back before each call that is lent the book, and took them out again
  after. A record of over 128 bytes is kept in one piece now: 0.75 to 0.57.
  `-DHEW_SPLIT=1000000` turns that off. The C keeps its book in globals.
  The rest, found before that by changing one thing at a time:
  - Four loads for each `le32`, and eight for an id. gcc will not join them, in
    any of a dozen ways of writing it, so `hewc.py` does: a function that only
    puts neighbouring bytes together is one load. 0.76 to 0.73, and the same
    for the changed one.
  - Numbers printed a digit at a time, into its own buffer. Eight at a time and
    stored at once, it would be 0.70. The entry stays as it was written, so
    that is not in its figure. It is in `put_number`, whose digits are now
    stored by one instruction: a loop that appends the low bytes of a number is
    compiled as that where the list has room. An exchange that prints through
    `std/bytes` went from 1.06 to 0.76.
  - The ids, 0.03 at most. The book ends with 308,000 orders, and they and
    their `map` come to about 18 MB, which is all the last level of cache.
    A `map` with its value in the entry and the row worked out from the key, so
    16 bytes and not 20, saves 0.02. Seven flat tables, half to seven eighths
    full, did no better than 0.03 and some were worse. So was a `map` with half
    the rows. Finding each id twice, for `has` and then `keep`, costs nothing
    that shows: the second time it is in cache.
  - It was not page faults, system calls (1,730 to that C's 2,258), the
    back-edge poll, steered branches, or that C's batches and prefetching,
    which gain it nothing. hew guesses more branches right than it does.
- **`ordered`**, which the exchange's first engine keeps its prices in: 58% of a
  million prices was two binary searches, and 30 million wrong guesses at which
  half to look in, to the quicker C's 6. A search that halves what is left is
  now compiled with no branch, and `core/ordered.hew` has both of its searches
  halve the same number of times whatever the key: 0.97 s to 0.84, and 0.85 to
  0.71 on ordinary trading. Without the second part the first is a loss.
  With no guess nothing is fetched early, which costs more than it saves past a
  few million items, so while the halves are over 1 KB the middle of each is
  fetched: no slower than before from 28 items to 29 million, and up to 39%
  quicker. Remembering the last place found, for the `has` and `keep` of one
  key in two functions, saved 9% on a million prices and lost 1 to 2% on
  ordinary trading, and was left out.
- **Memory**: a list doubles as it grows, which costs nothing that shows: a large
  one is moved by the system's page tables, and the half not yet used is never
  touched. What did cost was holding what was done with. reverse-complement
  held the whole file and now one sequence, 243 MB to 122; k-nucleotide the
  file and the third sequence, and now only that one, 370 to 127. And the
  compiler kept a list that had been replaced until the function ended, which
  was 75 MB of reverse-complement's.

### VACID-0: the sparse array

Leino and Moskal, VACID-0, 2010, section 2 (KRML 209,
<https://microsoft.com/en-us/research/uploads/prod/2008/12/krml209.pdf>).
`vacid/sparse.hew` is the structure and the paper's harness;
`vacid/replay.hew` is a driver that the suite compares with a Python model.
`put` is the paper's `set`, a name hew keeps for the type.

Proved, which is the paper's Tasks 0 and 1:

- `create` reads as 0, the paper's default, at every slot, for arrays of
  any contents.
- `get` returns the slot's value.
- `put` makes slot i read `v`, every other slot as before, size unchanged.
- There is always room when a slot is new, so `put` asks only that i is in
  range. `full` is the counting argument: an ordinary `fn`, by a loop.
- The harness, with arrays of 10 and 20.
- All indices in range, no overflow, termination.

Not proved, or different:

- hew cannot erase proof-only code, so using `full` leaves a comparison in
  the compiled program, `s.n < size(s)`, once for each new slot. It is
  always true. The `else` that calls `full` is never reached.
- The paper wants all three operations in constant time. `get` and `put`
  are; `create` copies its three arrays, because a list is a value, so
  compiled it is linear. Complexity is not something hew states or proves.
- A caller's proof unfolds facts, so the harness is not verified against a
  hidden representation, as the paper asks: hew has no abstract types.

Three broken versions of `put` (a skipped write, a wrong index, `n` not
advanced) are each refuted and each trap when run. `tests/run_tests.py`
makes them from the source by replacement.

Lines are non-blank and non-comment. "Spec and proof" is contracts,
invariants, facts and predicates, ghost code and lemmas. Harness and
allocators are apart.

| | Task 1 | code | spec and proof | obligations | checking |
|---|---|---|---|---|---|
| hew `sparse.hew`, structure | yes | 27 | 74, of which the counting argument 44 | 156 for the whole file | 1.3 s wall for the whole file (1,133,264 solver steps) |
| Dafny `SparseArray.dfy` | yes | 33 | 57 | 7 verified (136 assertions in the log) | 3.3 s wall, Dafny 4.9.0 |
| Why3 `vacid_0_sparse_array.mlw` | yes | 31 | 43 | 18 goals incl. harness | 3.4 s total prover time |

- hew's harness and junk arrays add 31 lines of code and 11 of spec.
  Dafny's array allocator adds 11 of code and 3 of spec; it has no harness.
- hew and Dafny were timed on the same 2-core machine, best of three. The
  Why3 time is as recorded in its session file, on their machine, with the
  best prover for each goal.
- Each tool counts obligations differently.
- Dafny's proof uses ghost fields holding a permutation, and Why3's a
  library lemma (`MapInjection.surjective`). Neither survives into the
  compiled program. Why3 is given the counting argument; hew has no library
  of lemmas and proves it here.
- Sources:
  [SparseArray.dfy](https://github.com/dafny-lang/dafny/blob/master/Source/IntegrationTests/TestFiles/LitTests/LitTest/vacid0/SparseArray.dfy);
  the [Why3 gallery entry](https://toccata.lri.fr/gallery/vacid_0_sparse_array.en.html),
  and `examples/vacid_0_sparse_array.mlw` with its `why3session.xml` in
  <https://github.com/AdaCore/why3>.

To reproduce hew's figures (the tally comes last; the `r` figures are
steps):

    time python3 interpreter/hewprove.py benchmarks/vacid/sparse.hew

### VACID-0: the binary heap

The same paper, section 4. `vacid/heap.hew` is the heap, the sort and the
paper's harness; `vacid/heapsort.hew` is a driver, for the suite to compare
with Python's sort and for `record.py` to time.

Proved, which is the paper's Tasks 0 and 1:

- `heap_sort` leaves its argument in order.
- **It leaves the same items, each as many times.** hew has no multiset, and
  `count` is something the prover cannot express, so this is said with
  evidence: the sort returns where each output came from and where each input
  went. Each undoes the other, so places are paired one to one, and paired
  places hold the same value. Neither half is assumed or trusted.
- `insert` adds one copy and `extract_min` removes one, which is the least.
  Every other copy is still held, with the value it had.
- The harness, `{42, 13, 42}`: both assertions, from the sort's contract.
- All indices in range, no overflow, termination. Nothing in the file is
  trusted.

Not proved, or different:

- A copy in the heap has a name, which the caller chooses and `insert` takes
  as a second argument. It is what makes two copies of 42 two things. The
  paper's `insert` takes the value alone.
- **The evidence is paid for at run time**, since hew cannot erase
  proof-only code: a name beside each value, a list of where each name is,
  the pairing, and `least`, a loop down the levels before each extraction.
- As with the sparse array, facts unfold in a caller's proof, so the sort is
  not verified against a hidden representation; and that the operations are
  logarithmic is not stated or proved.

Three broken versions (`put` writes 0 for the value, a sift that sinks past
the greater child, one that stops rising below the root) are each refuted
and each trap when run. The first sorts to all zeros, so it is in order and
wrong. Two more, about the items alone:

- A sort that writes one item twice does not prove and traps. The solver
  runs out of steps on it and finds no counterexample, so that is UNKNOWN
  and not REFUTED.
- With `same_items` taken out of the sort's contract, and the length left
  in, the paper's second assertion is refuted.

Lines are counted as above. "Spec and proof" includes `least` and the
pairing.

| | Task 1 | code | spec and proof | obligations | checking |
|---|---|---|---|---|---|
| hew `heap.hew` | yes | 94 | 232 | 552 for the whole file | 6.8 s wall for the whole file (16,520,772 solver steps, no query over 233,344) |
| Why3 `vacid_0_binary_heaps` | yes | 342 for both | and 687 of Coq | 38 goals, as 164 proofs, 4 of them by hand in Coq | 26.9 s total prover time |

- hew's harness adds 8 lines of code and 2 of spec.
- Why3's code and spec share lines, so they are not split. Its time is as
  recorded in its session file, on their machine, with the best prover for
  each goal. It proves a heap held in a pure value, and its spec is of bags,
  which are erased.
- Dafny's `vacid0` tests have no binary heap.
- Source: `examples/vacid_0_binary_heaps` in
  <https://github.com/AdaCore/why3>, described in Tafat and Marché, *Binary
  Heaps Formally Verified in Why3*, INRIA RR-7780, 2011.

Timed, sorting 4,000,000 numbers of a million values, so nearly all are
repeated. Whole programs, best of five and rivals' best, i7-1270P at 2.2 GHz; all four outputs
agree:

| | wall | memory |
|---|---|---|
| hew | 0.700 s | 33 MB |
| C, heapsort on bare ints | 0.728 s | 33 MB |
| C, `qsort` | 0.938 s | 33 MB |
| C, heapsort carrying the evidence | 1.719 s | 93 MB |

The proof needs each item to say which it is, and lists of where each has gone.
Nothing that runs reads them, so `hewdead.py` leaves them out of the program: with
them hew took 1.286 s and 95 MB. The last row is what they cost C, and is no longer
like for like. The C
sorts are one file, `gcc -O3 -march=native -o DIR/hs_c
benchmarks/vacid/heapsort.c`.

To reproduce:

    time python3 interpreter/hewprove.py benchmarks/vacid/heap.hew
    python3 benchmarks/record.py --rivals DIR --runs 9 heapsort

### LRAT: a proved proof checker

`lrat/lrat.hew` reads a DIMACS CNF and an LRAT proof that nothing satisfies
it, and says VERIFIED or NOT VERIFIED and why. The format is as in Cruz-Filipe,
Heule, Hunt, Kaufmann and Schneider-Kamp, *Efficient Certified RAT
Verification*, CADE 2017 (<https://arxiv.org/abs/1612.02353>).

Proved, in the contract of `check`:

    ensures result.why == fine() ==> !satisfies(a, f)

where `f` is the clauses read and `a` is an assignment. hew cannot say "for
every assignment". A contract does hold for every argument, though, and no
code reads `a`, so the answer is the same whichever is given: when it is
VERIFIED, none satisfies `f`. Also proved: indices in range, no overflow, and
termination, whatever the input.

**Trusted**, beyond the prover, the compiler and `std/io.hew`:

- **That `cnf` read what the file says.** The theorem is about the clauses hew
  read, not the file. It refuses a header that disagrees with the clauses. The
  suite compares it with a reader in Python, which is a test and not a proof.
  Reading the *proof* is not trusted: every step of whatever was read is
  checked.
- **That no code reads `a`.** hew cannot state it. The suite settles it from
  the syntax tree, and catches three programs that break it.
- **That `main` prints what `check` returned**, and that `satisfies` says what
  it should. They are short, to be read.

Refused, or different:

- **RAT steps are refused by name.** One keeps a formula satisfiable without
  following from it, so the assignment that satisfies the clauses may have to
  change. The new one would have to be held by code, which would then read
  `a`. A solver that adds variables needs them; CaDiCaL's default here does
  not.
- Clause numbers have to rise, which the paper expects in practice. Up to
  268,435,455 clauses and 67,108,864 variables, a CNF under 1 GB, and under
  4 GB in all.
- It stops at the empty clause, and does not read what follows.
- Input is one stream: the CNF's size in bytes, a newline, the CNF, the proof.

      python3 interpreter/hewc.py benchmarks/lrat/lrat.hew main OUT
      { stat -c %s F.cnf; cat F.cnf F.lrat; } | OUT

The rivals are `lrat-check` from `marijnheule/drat-trim`, which is C and not
verified, and `cake_lpr` from `tanyongkiam/cake_lpr`, which is verified down to
machine code, its parser included. **That is a stronger theorem than hew's**,
and it takes RAT and PR steps as well. Both are built with their own `make`.
Proofs are from CaDiCaL:

    cadical -q --lrat --no-binary NAME.cnf DIR/NAME.lrat

Timed on 100 proofs of SATLIB's uuf250, 3.0 GB in all: 17,778,519 clauses
added, none by RAT. Totals, best of three, hew at 9b4016a, i7-1270P at 2.2 GHz. All
three verify all 100:

| | wall | peak |
|---|---|---|
| hew | 35.4 s | 111 MB |
| `lrat-check`, `-O3 -march=native` | 80.5 s | |
| `cake_lpr` | 201.3 s | 2,006 MB, a heap it was given |

- **`cake_lpr` is not its authors' fastest.** `cake_lsr`, in the same
  repository, is newer, and reads only binary proofs, so it is not in the race.
  On binary proofs of the first three problems it takes 0.62 s to 0.84 s, and
  hew 0.30 s to 0.47 s on the text: about twice as long, not six times.
- Why hew is faster than `lrat-check` is not established. `lrat-check` reads
  with `fscanf`, which is the first thing to look at.
- `lrat-check` also reads two files where hew reads one.

`lrat/corrupt.py` damages proofs and tries solvable problems, seed 1:

- Ten proofs damaged eight ways each (a wrong hint, one dropped, one negated, a
  dropped step, a clause deleted while still needed, a literal flipped or
  dropped, a proof cut short): all three refuse all 80.
- 400 solvable problems, under proofs that cannot be right: hew accepts none
  and `cake_lpr` none. **`lrat-check` accepts 100**, every one it was given with
  the line `1066 0 0`, which is the empty clause with no hints.

To reproduce, with `lrat-check` and `cake_lpr` in RIVALS:

    python3 interpreter/hewprove.py benchmarks/lrat/lrat.hew
    python3 benchmarks/lrat/corrupt.py --rivals RIVALS --satlib DIR \
        --proofs DIR --cadical PATH
    python3 benchmarks/record.py --rivals RIVALS --satlib DIR \
        --proofs DIR --runs 3 lrat-uuf250

### lru: the cache

`order.hew` is what was used when, `table.hew` which slot a key is in, and
`cache.hew` the two together. The benchmark only counts hits. What is proved
is that it is a least-recently-used cache:

- `get` finds a key if any slot has it, marks it the last used, and changes
  no other entry. If it says no, no slot has it, and nothing has changed.
- `put` leaves the key holding its value, last used. A key already held
  keeps its slot, a new one takes a free one, and if there is none it takes
  that of the entry used longest ago. Every other entry is as it was.
- No key is held twice, and there are never more entries than the limit.
- `oldest_is_oldest`: in any order at all, nothing was used before the entry
  it puts first. It is a theorem, not a check, and the cache never runs it
  but on a branch that cannot be reached.
- No row of the table can fill, by the counting argument of the sparse array.

Not proved, or different:

- `used`, a clock value for each entry, is kept at run time only to say what
  "longest ago" means. hew cannot erase it.
- That a lookup takes constant time on average is neither stated nor proved.
- That the random numbers are the benchmark's: the counts match its files.

Unlike `lru`'s Rust and Go, which take a hash table from a library, this one
has its own, for u32 keys only, and masks the key instead of hashing it. That
is quicker, and these keys are random. Keys that share their low bits would
all go in one row.
