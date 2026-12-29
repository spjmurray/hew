<p align="center">
  <img src="docs/mascot-detail.svg" width="340"
       alt="A man in a toga, mallet raised, chiselling a face out of a block of stone">
</p>

<h1 align="center">hew</h1>

<p align="center">
  <em>A programming language designed for a machine to write and a human to trust.</em>
</p>

---

hew is an experiment in what changes when you assume the author is an agent.
The usual trade — expressiveness for the author against confidence for the
reader — is the wrong one to make when the author writes code faster than
anyone can review it. hew spends author convenience freely and buys back
things a reviewer can check: what a function may do, what it may fail with,
what it promises, and what the compiler has actually proved.

**Status: research prototype.** There is an interpreter, a type checker, a
borrow checker, a verification-condition generator with a Z3 backend, and a
module system with a lockfile and a signature-variance law. A C backend
compiles a subset, and only what is proved. Calls can run at once, share what
one task holds, and serve whoever connects; the rest of concurrency is designed and not built. Nothing here is ready to use for anything.

## How fast it is

Single-threaded programs, 27 December 2026, seconds, less is better. Every hew
program here is proved free of overflow and of reads out of bounds, and to end.

| | hew | against |
|---|---|---|
| checking 100 SAT proofs | **35.4** | 80.5 `lrat-check`, in C; 201 `cake_lpr`, verified |
| 10,000 digits of pi | **0.55** | 1.06 C, with GMP; 1.88 Go; 2.60 Rust |
| least-recently-used cache | **0.161** | 0.172 Rust, unsafe; 0.254 Rust, safe; 0.522 Go |
| matching engine for an exchange | **0.55** | 0.57 C; 0.64 Rust; 0.81 Go |
| fannkuch | 3.73 | **3.61** the same in C |
| binary-trees | 13.8 | **12.5** the same in C; 12.7 Rust; 22.7 Go, whose collector has threads |
| reverse-complement | 0.49 | **0.45** C |
| k-nucleotide | 5.16 | **4.47** Rust; 5.29 C |
| heapsort | **0.70** | 0.73 C |

- `cake_lpr` proves more than hew does, down to its machine code, and its authors
  have a faster checker that reads only binary proofs.
- The best of each language's entries that we raced, which are not always the best
  there are.
- Of these, memory is level with the leanest rival where we measured it, but for the
  matching engine, which takes up to 1.8 times as much, and binary-trees, 257 MB to
  Go's 215.
- Heapsort's proof needs to know which item is which. The program that runs does
  not, so the compiler leaves that out.
- An i7-1270P held at 2.2 GHz, so that it does not slow as it warms. Compare along a
  row, and not with figures from elsewhere.
- `python3 benchmarks/record.py --show` has all twelve, with threads, pools and
  the rest. [`benchmarks/README.md`](benchmarks/README.md) says where each rival
  is from and what is not like for like.
- [`benchmarks/exchange/`](benchmarks/exchange/README.md) is the engine written
  by agents in each language, with how long they took and what went wrong.

## The name

To *hew* is to cut and shape — and to *hew to* something is to hold
closely to it. The language leans on both senses. Code is shaped to a
specification, and what the compiler does is check that it has not
drifted from it. The word is also blunt and short, which suits a
language whose diagnostics are either "fine" or "broken" and never a
warning.

The mark is the same idea: a block cut through, the piece that came away
displaced along the normal of the cut, nothing else moved. The gap is a
kerf, not a fold.

## What the language is for

Eight principles govern every decision, recorded in full in
[`docs/DESIGN.md`](docs/DESIGN.md). The two that do the most work:

- **Fail closed.** A check that cannot be made is a refusal, never a pass.
  The verifier reports `UNMODELLED` for an obligation it cannot express and
  exits non-zero; it never turns ignorance into a tick.
- **No warnings.** Either something is fine and handled, or it is broken.
  A diagnostic nobody acts on is a diagnostic that should not exist.

## What is distinctive

- **Effect rows.** `uses { mem.alloc, clock.deadline }` — a closed set,
  checked. A function that declares nothing can do nothing, including
  suspend.
- **Error rows.** Closed, and checked at *every* call, not at a marked one.
- **`fact`.** Total, pure, effect-free declarations. The only thing a
  specification may call, which is what makes specifications evaluable
  rather than merely readable.
- **Refinement types, checked at construction.** `type Prefix = u8 where
  this <= 32`. Acquiring a refinement is explicit; forgetting it is not.
- **Linear types** with `discharged_by`, and a grace budget for discharge on
  the unwind path.
- **Deadlines.** Interruption is not an error variant and cannot be caught.
  `within <ms> { } else { }` is a scoped budget that can only tighten — the
  only catchable deadline there is.
- **Checked arithmetic.** Every operation carries a no-overflow proof
  obligation. The profiling that decided this is in `benchmarks/overflow/`:
  in a reduction, the discharged obligation is what buys back the
  vectorised loop, so verification pays for itself rather than costing.
- **A lockfile that records the promise.** `hew.lock` pins a dependency's
  canonical signature, not just a hash, and a signature-variance law decides
  what counts as a breaking change.

## Layout

```
interpreter/   lexer, parser, checker, type checker, borrow checker,
               VC generator, prover driver, module system, lockfile tool,
               C backend
core/          the hash and the tree that `map` and `ordered` run, in hew, proved
std/           bytes, input and output, a screen, a canvas and sound
docs/          DESIGN.md (authoritative), GUIDE.md (how to write hew),
               LIBRARY.md (what there is to call), GRAMMAR.md (asserted by
               tests), MAP.md (why the maps are as they are)
examples/      the corpus, including deliberate rejection suites
tests/         run_tests.py, which runs the suite in parts/, and the fuzzers
rigs/          the experiments behind the design
benchmarks/    the measurements that back specific design decisions, and in
               exchange/README.md how hew does against C, Rust and Go
```

## Running it

Needs Python 3.11+, `z3-solver` for the prover, and a C compiler for the
backend.

```sh
pip install z3-solver

python3 tests/run_tests.py                        # the suite
python3 interpreter/hew.py check examples/cidr.hew
python3 interpreter/hew.py run   examples/loop.hew
python3 interpreter/hewprove.py  examples/loop.hew   # obligations + verdicts
python3 interpreter/hewc.py benchmarks/fannkuch/fannkuch.hew fannkuch /tmp/fk
/tmp/fk 10 3628800                                   # compiled, native
```

`check` and `hewc.py` keep what they prove in `~/.cache/hew` and prove only
what has changed since. `hewprove.py` proves everything, every time.

`examples/fact.hew` and `examples/recurse.hew` are rejection suites. They are
*supposed* to fail to check; a run that accepts them is the bug.

## Reading the design

[`docs/DESIGN.md`](docs/DESIGN.md) is the authoritative document and is the
only thing worth reading at length. Two sections in it are worth more than
the rest:

- **§14, the ledger of rejected ideas.** Every approach tried and abandoned,
  with the reason. It exists so the same mistake is not made twice, and it is
  longer than the list of things that worked.
- **§16, the open questions.** Ordered by how much damage a wrong answer
  does, and honest about what is still broken — including arithmetic in
  the corpus that is genuinely unbounded and refuted with a witness.

To see where the proofs stand, run `interpreter/hewprove.py` on a file in
`examples/`. PROVED, REFUTED, UNKNOWN and UNMODELLED are counted
separately, and only the first is a pass. `loop.hew` holds one deliberate
refutation.

`tests/unsound/` holds false programs that hew once accepted. None may
prove. `tests/fuzz.py` looks for more.

## Provenance

Designed and built in conversation between Simon Murray and Claude. The
adversarial reviews that found most of the real defects were run by separate
agents against the implementation, and what they found is recorded rather
than quietly fixed.

## Licence

Apache 2.0, see [`LICENSE`](LICENSE), but for `examples/duke`, which follows Ken
Silverman's Build engine and 3D Realms' game and carries their terms: see
[`examples/duke/LICENCE.md`](examples/duke/LICENCE.md).
