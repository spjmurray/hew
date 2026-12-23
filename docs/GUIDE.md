# Writing hew that proves

`GRAMMAR.md` says what parses. This says what gets past the prover, which
is a different and much harder question. Everything here was learned by
getting it wrong first; the examples are drawn from files in `examples/`
that check and prove today.

Read this before writing hew. Writing it from the grammar alone produces
plausible code carrying a dozen obligations nobody stated.

---

## The one idea

**Every bound your code relies on must be written down, in the place it
is true, and that place is almost always a type.**

Code that "works" usually works because its callers happen to honour
something nobody wrote down. The prover does not grant that. It will
hand you a counterexample built from exactly the case your callers never
produce — and the fix is never to patch the algorithm, it is to state
what you were already relying on.

If you remember one thing: **when an obligation is refuted, do not
change the code. Find the assumption and write it into a signature.**

---

## 1. Arithmetic is checked, so bounds are mandatory

Every `+`, `-` and `*` carries a proof obligation that the result fits
its declared width. `u32` arithmetic that can reach 2^32 is refuted, with
a witness.

This bites most often where a field is multiplied:

```
type Solver = {
    nvars: u32,
    trail: list<u32>,
    ...
}
    where decisions <= limit,
          // `nvars * 2` is the trail bound below, and it has to fit u32.
          nvars <= 2147483647,
          len(trail) <= nvars * 2
```

One missing conjunct here produced **37 refutations** across five
functions, because every site touching a `Solver` owed the
multiplication and nothing discharged it.

**Conjunct order matters.** Each `where`, `requires`, `ensures` and
`invariant` clause may assume the ones before it. The bound must precede
the clause that needs it. This is also true of loop invariants:

```
invariant i <= n,                      // states the bound
          total == i * (i + 1) / 2     // ...which makes this total
```

Reversed, the second clause is not well defined and the whole thing is
refuted.

**Unsigned subtraction underflows.** `a - b` owes `a >= b`. Prefer
writing a bound as a subtraction you can discharge rather than an
addition you cannot:

```
requires budget <= 1000000 - r.iteration      // total
// not: budget + r.iteration <= 1000000       // the sum can overflow
```

---

## 2. Put the bound in the type, not in every `requires`

A precondition repeated at every call inward is a smell. State it once,
as a refinement type, and it is discharged where the value is built:

```
type Prefix = u8 where this <= 32

fact netmask(p: Prefix) -> u32
    ensures popcount(result) == p
{ if p == 0 { 0 } else { shl(4294967295, 32 - p) & 4294967295 } }
```

The binder in a scalar refinement is `this`. In a record's `where` you
name the fields directly.

A `fact` **may not carry a `requires`** — nothing discharges a
precondition in specification position — so for a `fact` the type is the
only place a bound can go.

### Acquiring a refinement is explicit

Forgetting a refinement is implicit: a `Prefix` *is* a `u8` and reads as
one. Acquiring one is not. `Prefix(x)` is a construction, and it owes
the `where`:

```
fn mk(raw: u8) -> Prefix
    requires raw <= 32        // discharges the construction below
    uses { }
{
    Prefix(raw)
}
```

With the `requires`, or with an in-range literal, the obligation
discharges statically and costs nothing at run time. Without it, it is
refuted with a witness.

A refinement propagates up the call chain until someone constructs. That
is the intended cost: the check lands at the real boundary, where data
arrives, instead of being re-stated at every call inside.

---

## 3. A loop needs an invariant that carries everything it destroys

A loop is summarised by its invariant. Every variable the body writes —
**including one passed as `&mut` to a call inside the body** — is
havoced, so anything the rest of the function needs about it must be in
the invariant or it is gone.

```
while left > 0
    invariant left <= budget,
              // what keeps step's precondition true every time round
              left <= 4294967294 - r.iteration
    decreases left
{
    let n = step(r);
    left = left - 1
}
```

### The measure must fall on the LAST iteration too

This is the single most common refutation after arithmetic. A loop
driven by a flag does not shrink anything on the iteration that clears
the flag:

```
let progress = true;
while progress
    invariant len(s.trail) <= s.nvars * 2
    decreases s.nvars * 2 - len(s.trail)     // WRONG
{
    progress = step(s);
}
```

On the final pass `step` returns false, the trail does not grow, and the
measure is unchanged. The flag has to be part of it:

```
    decreases (if progress { s.nvars * 2 - len(s.trail) + 1 } else { 0 })
```

Check the `+ 1` cannot overflow, or arrange the guard so the measure is
already at least 1 on entry to the body and dropping to 0 is a strict
fall.

**Only do this when the body can run without moving the real measure.**
A loop whose every pass advances an index needs no flag term, and
adding one is strictly worse — it carries an overflow obligation for
nothing.

### `decreases` differs between the prover and the runtime

The prover builds the measure under the invariant **and the guard**, so
it never asks you to prove it is total on entry. The interpreter
evaluates it once before the guard is first tested, so `cap - i` with
`i` starting at 1 traps at run time for `cap == 0` even though the
prover is content.

Two behaviours, not one rule. Write a measure that is total on entry —
`max(cap, 1) - i` — and both agree. If you only prove, you will not
find this; if you only run, you will find it as a trap.

---

## 4. A function that mutates must say what it changed — and what it did not

A `&mut` argument is a different value after a call. The caller knows
nothing about it beyond what the callee's `ensures` says.

**Progress** — needed by any loop measured on something a call grows:

```
fn step(s: &mut Solver) -> bool
    ensures result ==> len(s.trail) > old(len(s.trail)),
            len(s.trail) >= old(len(s.trail))
    uses  { clock.deadline }
```

`old(e)` is `e`'s value on entry. It is legal in an `ensures` and in a
loop invariant, and not in a `fact` — a fact is pure, so entry and exit
are the same state.

**Frame conditions** — what the call did *not* touch. These are not
optional politeness; without them the caller must assume everything
changed:

```
fn propagate(s: &mut Solver) -> bool
    ensures s.decisions == old(s.decisions),
            s.limit == old(s.limit),
            s.nvars == old(s.nvars)
```

`solve` calls `propagate` then `decide`, and `decide` requires
`decisions < limit`. Without the frame condition that precondition
cannot be discharged, because as far as the prover knows `propagate`
rewrote `decisions`.

A loop whose enclosing function promises a frame condition must carry it
through the loop as well, since the loop havocs the argument:

```
    invariant s.decisions == old(s.decisions),
              s.limit == old(s.limit),
              s.nvars == old(s.nvars)
```

---

## 5. A body-less `fn` is trusted, so its contract is the whole check

A `fn` with no body is host-provided. Nobody verifies it; its signature
*is* the trusted surface. One that declares no `ensures` promises
nothing, and the caller gets nothing:

```
fn first_unassigned(s: Solver) -> u32
    ensures result == 4294967295 || result < s.nvars
    uses    { clock.deadline }
```

Without that `ensures`, `v * 2` on the result overflows and is refuted —
correctly, because an unconstrained `u32` really can be 2^31.

---

## 6. Talking about positions

`xs[i]` is allowed anywhere, including in a specification, and it owes
`i < len(xs)` as a proof obligation — bounded proves, unbounded is
refuted with a witness. Writing through an index is modelled too:

```
fn put(b: &mut Box, i: u32, x: u32) -> bool
    requires i < len(b.cells)
    ensures  b.cells[i].v == x,
             len(b.cells) == old(len(b.cells))
{ b.cells[i].v = x; true }
```

Element quantifiers say nothing about where a value sits, so a claim
about *positions* needs a range:

```
type Heap = { cells: list<Cell>, n: u32 }
    where n < len(cells),
          all i in 2 .. n :: cells[i / 2].v <= cells[i].v
```

`lo .. hi` is the integers from `lo` up to but not including `hi`, and
takes `all` and `any` only.

An empty collection needs its type at the binding:

```
let xs: list<Cell> = [];
```

The annotation is checked, so it cannot lie.

## 7. Specification position is restricted

A specification — `requires`, `ensures`, `invariant`, `decreases`, a
type's `where`, a `fails ... when` — may call a `fact` and never a `fn`.
A `fact` is total, pure, effect-free, has a body, and declares `ensures`
and nothing else.

Builtins available in specifications: `len`, `abs`, `popcount`, `empty`,
`min`, `max`, `shl`, `shr`, `append`, `pair`, `triple`, `old`. `min` and
`max` take exactly two arguments, which is the form that is total.

A quantifier is a back-edge, so a quantified `ensures` forces
`clock.deadline` into the row of even a leaf function. It is also
evaluated at run time, so a quantified postcondition on an O(1)
operation makes it O(n) when the program runs.

Quantifiers are `all`, `any`, `one`, `the`, `count`, written
`all x in xs :: P`. `the x in xs :: P` is the unique member satisfying
`P` — it owes **existence and uniqueness**, so guard it or state the
uniqueness invariant that makes it well defined:

```
type Trail = list<Step>
    where all st in this :: one o in this :: o.var == st.var
```

`count` needs cardinality and is not modelled.

---

## 7. A tautological `ensures` is refuted

`postcondition non-trivial` is an obligation in its own right. An
`ensures` that holds in every state is not a specification, and it is
REFUTED, not ignored. `ensures result >= 0` on a `u32` fails. So does a
frame condition on a field nothing else constrains.

## 8. Two live borrows are a static error

One call may not take the same place twice when either is `&mut`:

```
sift_up(h, h.n)            // error: two live borrows, one exclusive
let at = h.n; sift_up(h, at)   // fine
```

Read the index into a local first. This bites on the first `&mut`
helper you write.

## 9. Things that will waste your time

- **Quantifier words are keywords and cannot be field names.** `count`,
  `one`, `the`, `all`, `any`, `in`. A field called `count` produces a
  parse error that points at the next token and never mentions why.
- **There is no empty list literal.** `[]` has no element type, and the
  error suggests annotating the binding — `let` has no type annotation.
  Arrange for at least one element, or build the list in a `fact` with a
  declared return type.
- **A list cannot be written element-wise by value.** There is no
  `set_at`. Hold records in the list and write *their* fields —
  `xs[i].f = v` — which is modelled and is the O(1) array write. A write
  through a path re-checks the `where` of **every record on that path**
  at run time, so the containing record's invariant must still hold at
  the moment of the write. A structure that passes through states where
  its own invariant is false (a heap mid-sift) must therefore keep that
  property out of its `where` and state it in contracts instead.
- **`UNMODELLED` is not `checked`, and it is silent.** The prover
  reports what it cannot express and exits non-zero, but an unmodelled
  body hides *every* obligation inside it. You can see `0 REFUTED` and
  have verified nothing. Read the tally, not the exit status, and treat
  a rise in the obligation count as the signal that a restructure
  worked.

  What is not modelled today: `match`, an error handler (`let ... else`),
  and a quantifier `one`/`count` over a range. Everything else —
  indexing, indexed writes, list literals, calls, loops — is modelled.
  If a function comes out UNMODELLED, isolate the offending operation
  into its own small `fn` with a contract; the rest then proves and the
  trusted part is one line you can read.

- **A call is only summarised in certain positions.** As the value of a
  `let`, the right-hand side of an assignment, a bare statement, an `if`
  condition, or an operand of a non-short-circuit operator. A call in a
  `while` guard is built as a term and is *not* summarised. Hoist it:
  `let go = f(x); while go { ...; go = f(x) }`.
- **Run it as well as proving it.** `UNKNOWN` and `UNMODELLED` both mean
  "not proved", and a runtime trap is often the fastest way to find what
  the prover could not reach.

---

## 10. The loop you should follow

1. Write the signature, including the bounds you think you need.
2. `python3 interpreter/hew.py check FILE` — fix static errors.
3. `python3 interpreter/hewprove.py FILE --no-cache`. **Read the tally
   line first.** Count the obligations. A function you expected to
   generate ten and that generated none is unmodelled, which is a worse
   result than a refutation and announces itself far more quietly.
4. For each refutation, ask: *what did I assume that I did not write?*
   The witness is built from the case your callers never produce. Add
   it to a type, a `requires`, an `ensures` or an invariant. Do not
   change the algorithm.
5. Run the program. The prover and the interpreter check different
   things, and `decreases` is one place they genuinely differ.

A refutation is a question about your specification, not a complaint
about your code. An UNMODELLED is a question about your program's
shape.
