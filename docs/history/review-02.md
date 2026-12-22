# Adversarial review 2 — after `fact`, signature termination, `Interrupted`/`within`

Two reviewers, separate remits (static checker / runtime and threat model),
neither seeing the other's work. Every finding below was **re-verified
against the shipped bundle** before being recorded; each reports **0 static
errors**. Verification scripts: `/tmp/v/run.py`, `/tmp/v/run2.py`.

## Root cause, named independently by both

> The checks range over a graph built from `fn.body`, while the things that
> execute reach further.

This is the *same* root cause the §12 rewrite claimed to close, one level
out. `fact` moved the boundary; it did not close it. The new checks —
`check_fact_acyclic`, `sccs`, `calls_in` — are all built from bodies, so
everything that executes outside a body is invisible to them again:
`ensures`, refinement `where`s, the runtime's `discharged_by` edge, locals
the frame accumulates, and values the body constructs rather than receives.

## Verified findings

| # | finding | breaks |
|---|---|---|
| 1 | A `fact` cycle through `ensures` — host stack death, **0 safepoints** | "`fact` termination by acyclic call graph — implemented, **exact**"; "every specification bounded by the safepoint" |
| 2 | A cycle through a type's `where` (construct → refinement → fact → construct) — host stack death, 0 safepoints | the six-rule totality argument; the "closed list of seven places" |
| 3 | A linear value **created** in a function is owned by nobody: leaked on the success path *and* the interrupt path, and never must-consume checked | "linear discharge on the failure path — implemented"; "must-consume check — implemented". `owned` is built from parameters only |
| 4 | A `discharged_by` function that can be interrupted **re-enters itself**: 49,994 nested discharges, dead process, socket still unconsumed | §7's discharge argument, and §14's claim that `discharged_by` beats `defer` because the release cannot be skipped — it can, by being interrupted |
| 5 | An **empty effect row** runs 3.2 s / 810,900 safepoints of caller-sized quantifier work in a `requires` | §11's "an empty effect row means the function cannot loop and cannot recurse"; design-error 12 |
| 6 | The host stack is unbounded by anything in hew: `decreases` bounds the *value*, not the frame count. A correct recursion dies at depth 100 on stock CPython | §13's "1,290 safepoints … instead of overflowing the host stack" is calibrated to one budget and silently needs a 100× raised recursion limit |
| 7 | A bare fallible call with no `?` and no `else` is never row-checked | "the written `fails` row is the row" — enforced only on calls the author chose to mark |
| 8 | `xs[3]` is partial and allowed in specification position, while `at(xs, 3)` is banned for being exactly that. Fails with a raw host `IndexError` | the sixth totality rule; "specification position rejects partial operators" |
| 9 | Exhaustive `match` opts out if you add one arm from an unrelated type (`len(owners) != 1: return`) | "sum types, exhaustive `match` — implemented" |
| 10 | `min` and `max` are in `SPEC_BUILTINS` and are partial on an empty list — raw host `ValueError`, not `HewError`, `Raised` or `Interrupted` | "Each is total (defined on every input)"; nothing the host boundary can turn into a rejection |
| 11 | A `when` (and an `ensures`) reads the frame's **body locals**, and undefined names in specification position are never caught | §9's "a `when` sees the parameters and its own payload, and nothing else"; §3's local reasoning |

Also: a `match` inside a `fact` is never exhaustiveness-checked (`check_match`
is reached only from `walk`, which runs over non-fact bodies), so a `fact` can
be partial that way too. And refinements are not re-checked on `xs[i] = v` or
on the in-place list builtins, and `within` can resume past a refinement check
the interrupt abandoned.

**Not independent:** a safepoint in a postcondition lies outside the frame's
`Interrupted` handler, but a parameter is always consumed by then, so this
only reproduces via finding 3.

## Documentation faults found

- §12 **measures the 9.5 s quantifier and presents it as evidence the
  safepoint works**, without noticing the function containing it declares an
  empty row. The measurement is a refutation of §11, printed as support.
- §12 still says a quantifier raises `SpecBudget`; §9 says it was absorbed
  into `Interrupted`. The code raises `Interrupted`.
- §4 "Twelve example programs run" — six of the twelve are negative
  regressions that must *not* pass the checker.
- §5 "rows are mandatory … *designed; the parser makes every clause
  optional*" is a checkable rule left unenforced, which is principle 7
  violated in the same document that states it, and it reintroduces exactly
  the defaulting §14 rejected for hiding empty error rows.
- §11 "hew mandates `decreases` on every loop" is false — the parser accepts
  a `while` with neither clause.
- §3's trusted set omits: that a discharge cannot fail, the host call stack,
  the builtin totality claim, that specification evaluation terminates, and
  effect handler implementations. The runtime has a trusted set larger than
  the declarative one, and it is the part bearing "degrade, never die".

## What held

- `children()` is complete — diffed against a reflective walk over every node
  the parser can build across all twelve examples, zero gaps.
- Direct effect operations in specification position are genuinely closed.
  A1 and A2 from review 1 are properly fixed, through parentheses, quantifier
  bodies, `let` values and match arms.
- `&mut` on a fact, assignment in a fact, `while`/`raise`/`?`/`within` in a
  fact, the literal-divisor rule, and the `at`/`push`/`pop`/`set_at`/
  `truncate` exclusions all hold as written.
- `the` is sound at the level it claims — `one` and `the` share one loop and
  one hit count, and they could not be made to disagree.
- `within`'s tightening holds under every shape tried: loose, zero, negative,
  nested, and a fresh budget per loop iteration. `Interrupted` is genuinely
  uncatchable — no `else` arm, `match` arm or `?` reaches it.
- Loop and recursive-call safepoints fire on every back-edge as claimed.
