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
compiles a subset, and only what is proved. Nothing here is ready to use for
anything.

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
docs/          DESIGN.md (authoritative), GRAMMAR.md (asserted by tests)
examples/      the corpus, including deliberate rejection suites
tests/         run_tests.py — the whole suite, one file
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

Apache 2.0. See [`LICENSE`](LICENSE).
