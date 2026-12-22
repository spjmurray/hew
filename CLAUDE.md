# CLAUDE.md — working on hew

You are picking up a language-design project mid-flight. Read
`docs/DESIGN.md` before changing anything; it is the authoritative design and
it distinguishes **implemented** from **designed**. `docs/history/` is context
only — do not treat anything in it as current.

## What hew is

A language written by a machine and trusted by a human. The author may be
adversarial, so every construct is either **checked** (the compiler verifies it
against the code) or **trusted** (nobody verifies it). The trusted set is the
attack surface and must only ever shrink. See DESIGN §3.

## Layout

```
docs/DESIGN.md          authoritative design; read first
docs/GRAMMAR.md         the surface syntax, asserted against the parser
interpreter/hewtype.py  the type language and type checker
interpreter/hewborrow.py  static ownership: moves, exclusivity, must-consume
interpreter/hewvc.py    verification conditions; hewprove.py runs them
interpreter/hewmod.py   modules, content addressing, the variance law
                        hewlock.py commit|check runs it
examples/mod/           a worked two-module pair with a hew.lock
docs/history/           original sketch and three external reviews (context only)
interpreter/hewast.py   lexer + parser
interpreter/hewrun.py   static checker + tree-walking evaluator
interpreter/hew.py      CLI: check FILE | run FILE FN ARGS
examples/*.hew          programs that parse and run — the working language
                        (fact.hew and recurse.hew must NOT pass: they are
                        the rejection suites)
tests/run_tests.py      regression suite, 294 cases
sketches/*.hew          PRE-INTERPRETER design sketches; none parse (see below)
rigs/                   15 Z3 models behind design decisions; need `z3-solver`
tools/rbac_routes.py    call-graph analysis used on the identity codebase
tools/lowering.py       the coroutine-lowering keystone test (DESIGN §11)
benchmarks/micro/       Go micro-benchmarks
benchmarks/sat/         Go SAT architecture benchmark (needs go-sat source)
```

## Commands

```
python3 tests/run_tests.py            # must stay 294/294 (or more)
python3 tests/run_tests.py -v
python3 interpreter/hew.py check examples/identity.hew
python3 interpreter/hewprove.py examples/cidr.hew   # obligations + verdicts
python3 interpreter/hew.py run examples/loop.hew sum_to 100
pip install z3-solver && cd rigs && python3 rig10.py
```

## Rules

1. **Tests are the contract.** Run `tests/run_tests.py` before and after every
   change. A change that alters an expected result is either a deliberate fix
   (update the expectation *and* say why) or a bug.
2. **Every example is a test.** A new language feature is not done until an
   example in `examples/` exercises it and `run_tests.py` asserts the outcome,
   including at least one case that must be *rejected*.
3. **Check the assumption before adding the patch.** If a fix adds a rule, look
   for the assumption whose removal deletes a rule instead. See DESIGN §15.
4. **Keep the ledger.** When an idea is rejected, add it to DESIGN §14 with why
   and what replaced it. Do not relitigate ledger entries without new evidence.
5. **Say implemented or designed, never both.** Update DESIGN §4 when either
   changes. Overclaiming has happened repeatedly on this project; the review
   history records it.
6. **Build it before believing it.** Ten design errors were found by the
   interpreter that reasoning and Z3 models missed (DESIGN §13). Prefer running
   code to argument.
7. **Discount the rigs.** They were written and marked by the same author and
   revised when they disagreed. Treat them as evidence of internal consistency,
   not of correctness.
8. **One way to write things.** Adding syntax requires deleting a spelling or
   justifying why none exists. `the` is the only addition so far that earned
   it: without it a specification can count and test but never fetch.
9. **No warnings** (DESIGN principle 7). Never add a rule as a warning, a
   lint, or a comment convention. If it is checkable it is an error; if it
   is not checkable it does not go in. This is also why a wrong rule is
   expensive, which is what rule 10 is for.
10. **A rule that makes something unstateable is the wrong rule.** If a new
   restriction leaves an author no way to say a true thing, they will say a
   weaker thing instead, and the specification gets worse. Banning `/`
   outright did exactly that to `loop.hew`; the fix was to allow the case
   that is provably total, not to accept the weaker postcondition.

## Status

Working: parser; static checks (effect-row containment, error-row containment,
call-site effect obligations via syntactic entailment, `requires false`,
unreachable variants, `result` in `when`, non-exhaustive `match`, clause
order, loops must declare `clock.deadline`, **specification position**);
dynamic refinements, contracts, `&mut`, linear moves, `while` with
`invariant`/`decreases`, error rows with `?` and `else`, sum types, deadline
preemption at the `decreases` safepoint, and `fact`. A DPLL SAT solver
written in hew runs and agrees with brute force.

**`fact` — read DESIGN §12 before touching any of this.** A `fact` is total,
pure and effect-free and declares `ensures` and nothing else. Specification
position is a closed list of seven places, enumerated in
`Checker.check_specifications`; it may call a `fact` and never a `fn`. A `fn`
may call a `fact` freely. If you add a new place where a specification runs,
**add it to that one function** — the root cause of the worst hole in this
project's history was checks that ranged over `fn.body` while specifications
ran outside it.

**Termination is a signature obligation** (DESIGN §12). Anything with a
back-edge — a `while` or a recursive call — names a measure that strictly
falls and declares what can interrupt it. Recursion SCCs come from
`Checker.sccs`; the measure evaluation at a recursive call is also the
safepoint, so do not add a second preemption mechanism for it.

**Fail closed** (DESIGN principle 7). Two adversarial reviews found sixteen
holes and every one was the same shape: something unrecognised was allowed
by omission. The checker is built from two derived objects and everything
consumes them:

- `Checker.regions()` — every executable region, derived from the
  declaration dataclasses. It **errors if a declaration field it does not
  classify could hold code**. If you add a clause to the grammar, classify
  it there; do not remove the assertion.
- `Checker.graph()` — every call edge, including the two the runtime
  creates and no source line names: constructing a value runs its type's
  `where`, and failing while holding a linear value runs its discharge.

Cycle detection, the `decreases` obligation and the `clock.deadline`
obligation all come off that graph. **Operations create edges too**, not
just declarations: a field write re-runs the record's `where`, and
ownership follows a value into its fields. That was the third review's
root cause — derive from what RUNS, not from what is written. Specification position is an
**allow-list** — a new node type is refused until classified. Never add a
check that skips what it does not recognise.

**The written row is the row.** There are no implied variants; do not
reintroduce them. Interruption is `Interrupted` (DESIGN §9): not an error
variant, undeclarable, uncatchable, raised at every safepoint. A budget an
author may catch is opened with `within`, and it can only ever tighten.

**All five holes from the adversarial review are closed.** See DESIGN §16
for what is open now — the largest are that nothing is *proved* (no solver),
nothing checks a specification is the RIGHT specification, and a blocked
task still reaches no safepoint, which is a question for the execution
model rather than a hole in running code.

Not working, in rough dependency order:

1. **Type checker.** Parameter and field types are parsed and ignored. `u32`,
   `string`, generics, `&mut` are all unenforced statically.
2. **Static borrow checking.** Moves are caught when they happen at run time.
3. **Standard library.** The DPLL example needs **two** host helpers written
   in Python (`tests/run_tests.py`, "host prelude"), down from four: `lookup`
   and `unassigned_lit` are now facts in hew, because `the` can name the
   witness `one` asserts. The two that remain, `first_unit` and
   `first_unassigned`, are order-dependent — "the first such" is a traversal,
   not a property — and need a way to take a list apart. Maps and sets too.
4. **Rows mandatory, other clauses optional** (DESIGN §5). The parser
   currently makes every clause optional.
5. **Remaining vacuity checks** (DESIGN §12): postcondition non-triviality,
   load-bearing clauses, discharge-not-restate. Syntactic versions first.
6. **`refutes`, `lemma`, `assume`, `property`** — parse, then check.
7. **Sessions and channel levels.** Then the execution model in DESIGN §11:
   coroutine lowering driven by the effect row (the keystone — if the row
   cannot drive it, you are back to Go's stacks), bounded channels, EDF,
   admission control.
8. **VC generation to Z3**, emitting recurrence axioms, step-bounded, hashed.
   This is the point at which anything is actually *proved*.
9. **Modules and `hew.lock`.**
10. **Arenas and failable allocation.**

## Sketches

`sketches/` holds design sketches written before the interpreter existed.
None parse, each for a specific reason:

| sketch | first failure |
|---|---|
| `cdcl-idiomatic.hew` | line 25 — quantifier over a type in a `where` |
| `cdcl.hew` | line 32 — declaration form not supported |
| `corpus.hew` | line 35 — `Sorted<…> by …` refinement syntax |
| `identity.hew` | line 17 — `refutes` |
| `rbac.hew` | line 27 — tuple types |
| `syntax-model-02.hew` | line 146 — multi-line string with `\` continuation |
| `syntax-model.hew` | line 62 — `..` range expressions |

They also use `.` as the quantifier separator, which is now `::`. Bringing a
sketch up to the current grammar is a good way to find the next missing
feature; do it one sketch at a time and move each into `examples/` with tests
once it runs.

## Style

British English in prose and comments. Terse. Findings stated plainly,
including the ones that contradict earlier claims.
