# Writing hew that proves

`GRAMMAR.md` says what parses. `CLAUDE.md` states the laws. This says how
to get a program past the prover.

Everything here was re-checked against the prover as it stands. An
earlier version carried four rules that had quietly become false when the
generator changed, and an agent following it contorted working code to
satisfy obligations that were no longer raised. If this guide and the
tool disagree, the tool is right and the guide is a bug.

---

## 1. Work the one rule

Law 1 is the whole prover: **every operation is a call — it owes its
precondition, replaces whatever it may write, and assumes its
postcondition on that path.** Each construct is a signature for that
rule: what it owes, what it writes, what it leaves behind.

Three consequences explain most refutations:

- **What an operation owes, you must have stated.** Usually in a type,
  sometimes in a `requires`. Law 17: a refutation is a question about the
  specification, not the algorithm.
- **A fact lives only on the path that made it** (law 5). A callee's
  `ensures` is not available in the branch where the call did not happen.
- **What a call may write, it has written**, as far as the caller knows,
  unless the contract says otherwise. Hence frame conditions.

**`fact` is transparent; `fn` is opaque.** A `fact`'s body is its
contract and is unfolded at each use. A `fn` shows only its signature.
This decides loop guards: `while more(s, k)` tells the prover nothing if
`more` is a `fn` with no `ensures`, and everything if it is a `fact`.

---

## 2. Arithmetic owes its width

Every `+`, `-`, `*` owes that the result fits; `/` also owes a non-zero
divisor. Arithmetic that can reach 2^32 is refuted with a witness.

It bites hardest where a field is multiplied:

```
type Solver = { nvars: u32, trail: list<u32>, ... }
    where nvars <= 2147483647,        // so `nvars * 2` fits
          len(trail) <= nvars * 2
```

One missing conjunct there produced 37 refutations across five
functions: every site touching a `Solver` owed the multiplication.

**Clause order matters.** Each `where`, `requires`, `ensures` and
`invariant` clause may assume the ones before it, so a bound precedes the
clause that needs it:

```
invariant i <= n,                      // the bound
          total == i * (i + 1) / 2     // ...which makes this total
```

Reversed, the second is not well defined and the whole clause fails.

**Unsigned subtraction underflows**, so `a - b` owes `a >= b`. Prefer a
subtraction you can discharge to an addition you cannot:

```
requires budget <= 1000000 - r.iteration      // total
// not:  budget + r.iteration <= 1000000      // the sum can overflow
```

---

## 3. Put the bound in the type

A precondition repeated at every call inward is a smell. State it once as
a refinement and it is discharged where the value is built:

```
type Prefix = u8 where this <= 32

fact netmask(p: Prefix) -> u32
    ensures popcount(result) == p
{ if p == 0 { 0 } else { shl(4294967295, 32 - p) & 4294967295 } }
```

The binder in a scalar refinement is `this`; in a record's `where` you
name fields directly. A `fact` may not carry a `requires`, so for a
`fact` the type is the only place a bound can live.

**Acquiring a refinement is explicit.** Forgetting one is implicit — a
`Prefix` *is* a `u8` — but a `u8` becomes a `Prefix` only through
`Prefix(x)`, which owes the `where`. With a bound in scope, or an
in-range literal, that discharges statically and costs nothing at run
time. A refinement then propagates up the call chain until someone
constructs, which is the point: the check lands where data arrives.

**A field write is a construction** (law 1) and owes the `where` of every
type on the path — including records that merely *contain* what you
wrote. So a structure that passes through states its own invariant
forbids cannot hold that invariant in its type.

You can often avoid being in such a state. A heap sifted by moving a
**hole** — overwriting the vacated slot with the value that will sit
above it — satisfies its ordering at every single write. Sifted by
**swapping**, it does not. Prefer the hole: it is the difference between
stating the real property and settling for a weaker one.

---

## 4. Loops

A loop is a recursive function whose contract is its invariant.
Everything the body writes — **including anything passed as `&mut` to a
call inside it** — is replaced, so whatever the rest of the function
needs must appear in the invariant.

```
while left > 0
    invariant left <= budget,
              left <= 4294967294 - r.iteration   // keeps step's requires true
    decreases left
{
    let n = step(r);
    left = left - 1
}
```

The measure is owed at the back-edge, as a recursive call's is. Write the
measure that actually shrinks:

```
decreases s.nvars * 2 - len(s.trail)
```

A flag-driven loop needs **no** flag term in its measure. An earlier
guide said otherwise; that was scaffolding around a generator that owed
the measure in the wrong place, and both are gone.

A measure must be **total on entry** — the interpreter evaluates it
before the guard is first tested, even where the prover does not. `cap -
i` with `i` starting at 1 traps for `cap == 0`. Write `max(cap, 1) - i`
and the two agree (law 6).

If a measure exhausts the step budget, extract the costly part into a
`fn` with a contract so the query sees a summary rather than a term, or
write the loop as recursion. Both are ordinary, neither is a workaround.

---

## 5. Mutation

A `&mut` argument is a different value after a call, and the caller knows
only what the contract says.

**Progress**, for any loop measured on something a call grows:

```
fn step(s: &mut Solver) -> bool
    ensures result ==> len(s.trail) > old(len(s.trail)),
            len(s.trail) >= old(len(s.trail))
```

`old(e)` is `e`'s value on entry, legal in an `ensures` and in a loop
invariant, and not in a `fact` — a fact is pure, so entry and exit are
the same state.

**Frame conditions**, for what the call did *not* touch:

```
fn propagate(s: &mut Solver) -> bool
    ensures s.decisions == old(s.decisions),
            s.limit == old(s.limit)
```

Without these, `solve` cannot call `propagate` and then `decide`: as far
as the prover knows, `propagate` rewrote `decisions`. A loop inside a
function that promises a frame condition must carry it in the invariant
as well.

**A plain value is copied** (law 11), so binding a list copies it.
`let xs = h.cells` then writing `xs[i].v` does not touch `h`. Write back
explicitly.

---

## 6. Positions

`xs[i]` is allowed anywhere, specifications included, and owes
`i < len(xs)`. Writing through an index is modelled:

```
fn put(b: &mut Box, i: u32, x: u32) -> bool
    requires i < len(b.cells)
    ensures  b.cells[i].v == x,
             len(b.cells) == old(len(b.cells))
{ b.cells[i].v = x; true }
```

There is no `set_at`: hold records in the list and write *their* fields.
That is the O(1) array write.

Element quantifiers say nothing about where a value sits, so a claim
about positions needs a range. **`lo .. hi` is half-open** — `lo` up to
but not including `hi`:

```
type Heap = { cells: list<Cell>, n: u32 }
    where n < len(cells),
          all i in 2 .. n + 1 :: cells[i / 2].v <= cells[i].v
```

Note the `n + 1`: with a half-open range, `2 .. n` silently omits cell
`n` and states something weaker than you meant.

Ranges take `all` and `any`; `one` and `count` over a range are a static
error.

An empty collection takes its type at the binding, and the annotation is
checked, so it cannot lie:

```
let xs: list<Cell> = [];
```

---

## 7. Specifications

A specification — `requires`, `ensures`, `invariant`, `decreases`, a
type's `where`, a `fails ... when` — may call a `fact` and never a `fn`
(law 13).

Builtins: `len`, `abs`, `popcount`, `empty`, `min`, `max`, `shl`, `shr`,
`append`, `pair`, `triple`, `old`. `min` and `max` take exactly two
arguments, the arity that is total.

A quantifier is a back-edge, so a quantified `ensures` forces
`clock.deadline` into the row of even a leaf function — and it is
evaluated at run time, so a quantified postcondition turns an O(1)
operation into an O(n) one. A quantified `where` is dearer still: it is
re-checked on **every field write** to that record, so a dozen heap
operations can execute several hundred dynamic checks. That is the price
of stating the real property in the type, and it is usually worth
paying; know that you are paying it.

`the x in xs :: P` owes **existence and uniqueness**. Guard it, or state
the invariant that makes it well defined:

```
type Trail = list<Step>
    where all st in this :: one o in this :: o.var == st.var
```

A tautology is not a specification. `postcondition non-trivial` is its
own obligation, and `ensures result >= 0` on a `u32` is refuted.

---

## 8. What you will see, and what it means

| diagnostic | cause | what to do |
|---|---|---|
| `overflow` refuted | an unstated bound | state it, in the type if the value has one |
| `index in range` refuted | nothing bounds the index | `requires i < len(xs)`, or an invariant |
| `call precondition` refuted | the callee owes what the caller never established | add it to the caller's contract, or carry it in the invariant |
| `refinement after write` refuted | the write breaks a `where` on the path | restore the invariant before the write, or hold it outside the type |
| `loop measure falls` refuted | the measure does not shrink on some pass | measure the thing that actually shrinks |
| `loop invariant preserved` refuted | the body can leave a state the invariant forbids | strengthen the guard or weaken the invariant |
| `postcondition non-trivial` refuted | the `ensures` is a tautology | say something |
| `variant reachable` refuted | a `fails` row names a variant the contract makes impossible | delete it |
| `two live borrows` (static) | one call takes the same place twice, one of them `&mut` | read the value into a local first |
| `branches of 'if' have types … and …` (static) | an `if` with an `else` whose arms end in assignments of different types — an assignment has the type of its right-hand side | end both arms the same way, or make the `if` an expression and assign its result. A one-armed `if` with no `else` is fine |
| `UNKNOWN` / `canceled` | the query exceeded the step budget | **respell the obligation** — see below. Extracting the costly part into a `fn` usually does NOT help: it loses the store relation the caller needs |
| `UNMODELLED` | the prover cannot express it | isolate it in a one-line `fn`; the rest then proves |

A refutation is a question about the specification. `UNMODELLED` is a
question about the program's shape. `UNKNOWN` is a question about the
encoding's cost. None of the three is a complaint about the algorithm.

### When a quantified obligation goes UNKNOWN

Almost always the goal and the facts in scope have different *shapes*,
and the fix is to respell rather than to restructure:

- **Give the hypothesis the goal's shape.** A quantified goal discharges
  from a quantified hypothesis over the same range. It generally does
  not discharge from the equivalent named facts, even with the index
  lemma relating them supplied. The two directions are not symmetric.
- **Keep index arithmetic out of the quantifier.** Pass a child index in
  as a parameter with `shr(c, 1) == p` as a precondition, rather than
  writing `2 * p` inside the quantifier body.
- **Prove index relations away from the list.** A one-line `fn` whose
  body is the relation and whose `ensures` states it will prove on its
  own, and can then be handed to a list-touching query as a hypothesis.
  It is a lemma, and it is checked, not trusted.
- **Split an `if`-term that is being stored.** `h.cells[k].v = if c {a}
  else {b}` is one query over both arms; two arms each ending in a plain
  store are two smaller ones.

When probing whether the prover can establish a candidate lemma at all,
write it as an `ensures` and look for `postcondition non-trivial`
REFUTED. That reads like a failure and is the confirmation you wanted:
it means the prover proved the thing outright.

---

## 9. The workflow

1. Write the signature, including the bounds you expect to need.
2. `python3 interpreter/hew.py check FILE` — fix static errors.
3. `python3 interpreter/hewprove.py FILE`. **Read the tally
   first.** A function you expected to generate ten obligations and that
   generated none is UNMODELLED — worse than a refutation, and far
   quieter.
4. For each refutation, ask what you assumed and never wrote. The witness
   is built from the case your callers never produce.
5. Run the program as well as proving it. The two check different things,
   and a measure's totality on entry is one place they genuinely differ.
6. **Reduce before you reason** (law 20). A twenty-line reproduction
   beats an hour of reading the generator — it has twice found in one run
   what guesswork missed for an afternoon.
