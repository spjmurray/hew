# CLAUDE.md — the laws of hew

hew is a language written by a machine and trusted by a human. The author
may be adversarial, so every claim is either **checked** (the compiler
verifies it) or **trusted** (nobody does). The trusted set is the attack
surface and only ever shrinks.

`docs/DESIGN.md` is the reasoning, `docs/GUIDE.md` is how to write hew,
`docs/GRAMMAR.md` is the syntax. This file is the law. Where the code
breaks a law the code is wrong; where a law is wrong, change it here, in
its own commit, and say why. `docs/history/` is context, never current.

## The core

**1. Every operation is a call, and every call has a contract.**
There is one rule: owe the precondition; replace whatever the call may
write; assume the postcondition. `+` requires its result to fit, `append` that there is room. `xs[i]`
requires `i < len(xs)`. `the` requires exactly one match. Construction
requires the type's `where`. A field write IS a construction. A loop is a
recursive function whose contract is its invariant.

**2. A contract covers every exit.**
Normal, raised, interrupted. Each carries the state it leaves behind, and
each is checked where it leaves the function.

**3. A new construct may add a signature, never a proof rule.**
If a feature cannot be described by what it requires, writes and ensures,
the core is wrong. Fix the core.

**4. Nothing is assumed that is not owed somewhere.**
For every assumption the prover makes, name the line that owes it. If you
cannot, you have found a hole.

**5. An assumption belongs to the path that made it.**
Only a definition — true in every program — may be global. A fact that
escapes its branch can contradict another, and a contradiction proves
everything.

**6. The prover and the interpreter implement the same language.**
Where they disagree, one of them is wrong. Decide which, fix it, and add
a test that runs both. Never document the difference.

**7. Fail closed.**
What is not recognised is refused. What cannot be expressed is
UNMODELLED, which is never a pass. Lists of places to check are derived
from the syntax tree, not written by hand.

## The language

**8. Checkable means error; uncheckable means absent.**
No warnings, no lints, no comment conventions.

**9. The signature is the whole truth.**
The written row is the row. Nothing is implied, and a caller never needs
the body. A body-less `fn` is trusted, so its contract is all there is.

**10. One way to write a thing.**
New syntax deletes a spelling or shows that none exists.

**11. Plain values are copied; linear values move.**
No plain value is ever reachable under two names.

**12. Every back-edge owes a measure and can be interrupted.**
Loop or recursion, the same obligation: if it goes round again, the
measure fell. An interruption is not an error, cannot be declared, and
cannot be caught except by the `within` that opened the budget.

**13. A specification observes.**
Total, pure, read-only. It may call a `fact`, never a `fn`.

**14. Every callee is known statically.**
No function values. This is what makes the rows exact.

**15. A rule that makes a true thing unstateable is the wrong rule.**
The author will state something weaker instead. Turn the ban into an
obligation.

## How we work

**16. Look for the assumption to delete before the rule to add.**
If you are about to write "the same fault as the others", stop: that is
one missing rule, not another case.

**17. A refutation is a question about the specification.**
Ask what was relied on and never written, then write it in a signature or
a type. Change the algorithm only if it is wrong.

**18. A rising proved count is a symptom until shown otherwise.**
Twice it meant the prover had become unsound. `tests/unsound/` holds
false programs, each of which must trap when run and must not prove; any
soundness bug adds to it first. A prover change also runs `tests/fuzz.py`,
and a check that finds nothing must be shown able to find something.

**19. Every feature ships with a program it accepts and one it rejects.**
Tests are the contract. Changing an expectation needs its reason in the
commit.

**20. Reduce before you reason.**
A twenty-line reproduction beats an hour of reading the generator.

**21. Say implemented or designed, never both.**
Update DESIGN §4 with the change. Do not hand-copy figures into prose;
quote the command that produces them.

**22. Keep the ledger.**
A rejected idea goes in DESIGN §14 with why, and what replaced it. Do not
reopen one without new evidence.

**23. Nobody uses a slow compiler.**
Proof cost is a tested property: the suite fails if the corpus takes more
solver steps than its budget.

## Commands

```sh
pip install z3-solver
python3 tests/run_tests.py [-v]                 # the suite, all of it
python3 tests/run_tests.py PART...              # only these of tests/parts/
python3 tests/fuzz.py [N] [SEED]                # look for a falsehood that proves
python3 tests/fuzz.py 200 t --break             # show the fuzzer can find one
python3 interpreter/hew.py check FILE           # static checks, then proofs
python3 interpreter/hew.py run FILE FN ARGS
python3 interpreter/hewprove.py FILE
python3 interpreter/hewlock.py commit|check FILE
python3 interpreter/hewc.py FILE FN OUT         # compile; only what is proved
python3 tests/fuzzc.py [N] [SEED]               # compiled against interpreted
python3 tests/fuzzcache.py [N] [SEED] [--break] # look for a proof wrongly kept
```

## Where things are

| | |
|---|---|
| `interpreter/hewast.py` | lexer, parser, syntax tree |
| `interpreter/hewrun.py` | static checks, and the evaluator |
| `interpreter/hewtype.py`, `hewborrow.py` | types; ownership |
| `interpreter/hewvc.py`, `hewnum.py` | the prover; how it writes numbers for the solver |
| `interpreter/hewprove.py` | its driver |
| `interpreter/hewcache.py` | proofs kept, and what each depended on. Trusted |
| `std/`, `docs/LIBRARY.md` | the library and its index; run `python3 tools/library.py` after changing `std/` |
| `interpreter/hewc.py`, `hewcore.py` | the C backend; how it takes in what a map runs |
| `interpreter/hewdead.py` | leaves out of the compiled program what only a proof reads |
| `interpreter/hewpart.py` | copies only the fields that are read of what a function looks up |
| `core/` | what `map` and `ordered` run, proved. `hewcore.py` renames it, and nothing imports it |
| `interpreter/hewmod.py`, `hewlock.py` | the one loader, modules; the variance law |
| `examples/` | the corpus. `fact.hew` and `recurse.hew` must be refused |
| `tests/unsound/` | false programs. None may prove |
| `sketches/`, `rigs/` | pre-implementation. Evidence of consistency, not correctness |

## Style

British English. Terse. State findings plainly, including the ones that
contradict something written here.
