# How a program finds out that it is out of memory

**What came of this is `make_room`**, which is implemented, and DESIGN §10 says so. The rest is how it was
arrived at. The question was what §10 should say.

- **Errors**, which is what it says now: an allocation may raise `Exhausted`, and
  every function it can come out of says so in `fails`.
- **A budget**: a block with a limit and an `else`, as `within` is for time. No row
  changes. What is recovered is recovered at the block's edge.

The theory was that a budget is better: that errors cost too much to write and
prove, that a budget's edge is where memory can go all at once, and that a small
budget about one step still lets a solver drop a clause it has learnt.

A separate reviewer was asked to break the first version of this, and rejected it.
What it found was run again before it was believed. This is the version after.

## What was found

**1. Errors reach half of the functions, and cost the proofs next to nothing.** From
`cost.py`, over nine benchmarks: of 237 functions, 70 allocate and 115 would need
the row, in 193 calls. With the row added and something in each that may fail,
everything still proves, for between 1% fewer steps and 3% more. A budget about `main` is no cheaper to prove (up to 2.5% more), and
recovers nothing. So the cost of errors is in what is written, not in what is
proved, and only where nobody handles one: a function that does tells no caller.

**2. The row can depend on the compiler, and in these nine does not.** hew copies where
nothing in the source says so, and hewc leaves copies out when it can. With its moves turned
off the solver has 26 places that copy and not 11, and no row changes. But
`fn peek(xs: list<Num>) -> u32 uses { } { let ys = xs; len(ys) }` allocates with
them off and not with them on.

**3. A small budget about a step does not let a solver drop a clause.** This was
claimed, and is false. When a budget runs out, all that its body writes is unknown,
and learning writes the solver. From `fallback.hew`:

| after the step fails | may the solver still be used? |
|---|---|
| a budget about the step | **refuted** |
| an error from the step, caught by its caller | **refuted** |
| the same, where `when` names what still holds | proved |
| an error caught at the allocation | proved |
| a budget that writes nothing outside, its result put in after | proved |
| taking the room first, and not beginning without it (`reserve.hew`) | proved |
| asking what is left, and not beginning | proved |

Part of the first is the prover's: what a budget may write is forgotten by whole
names, where a call forgets only the field it was lent.

**4. Of those a budget allows, only asking is cheap.** From `drop.py`, on uuf250-010, 115,242
clauses learnt, best of three at a fixed 2.2 GHz:

| | s |
|---|---|
| as it is | 3.94 |
| ask what is left first | 3.94 |
| a budget about the step (refuted above) | 4.04 |
| copy the clauses first, one run | 20.4 |

**5. A budget is not needed to know where memory can go all at once.** hewc finds
that for a loop already, with `-DHEW_ARENA`, from what the body writes.

**6. Not beginning is not enough.** `survive.py` refuses to hold more than so many
clauses. Seconds, on two unsatisfiable problems:

| most clauses | go on without it | forget old ones |
|---|---|---|
| 6,000 | never ends | 8.4, and no end in 40 |
| 9,000 | never ends | 10.2, 17.0 |
| 12,000 | never ends | 7.2, 19.6 |
| no limit | | 2.2, 4.6 |

Without the clause the solver makes the same choice again, and spins. So DESIGN
§10's "degrades to DPLL" is not true of this one. Forgetting old clauses does work,
given enough room, and is slower.

**7. A budget would change rows.** Of the 115 functions, 24 do not declare
`clock.deadline` and 12 declare nothing, which DESIGN §11 says means there is nothing to
interrupt. If memory can stop them, law 9 wants it said.

**8. Asking first works, with real memory.** With `make_room` built, uuf250-010 in an arena
of so many MB, where the solver asks before it learns a clause and forgets old ones
if told no:

| MB | as it is | asking |
|---|---|---|
| 7 | runs out | runs out |
| 8 | runs out | **finishes** |
| 9 | finishes | finishes |

At first asking made no difference at any limit. The arena gave up at 12 MB with 5.1 free in the
wrong sizes, and `reduce` copied every clause before it dropped one. With both mended
the solver as it is needs 9 MB and not 14.

## What was proposed

The budget is withdrawn, and so is asking what is left, which would show a program what
its compiler chose to copy. In their place:

- **`reserve(xs, n)`, which may fail**, and changes nothing if it does. Only a
  function that means to recover says anything of it. Built as `make_room`, which
  answers yes or no, as the list is the same list either way.
- **Running out anywhere else ends the request**, and nobody in it can catch that, as with
  a deadline that was inherited.
- **An effect for memory in the row**, not built, of what allocates, as a loop has
  `clock.deadline`. That is one word in about half of all functions.

This reverses DESIGN §9 and §14, which have `Exhausted` written out for every
allocation.

## What this does not show

- `room`, in `cost.py`, is one failure at the head of each function, not one at each
  allocation. The true cost to the proofs is higher by an unknown amount.
- No program was written by hand with either. Rows were added by machine, and
  nobody handled an error or chose where a budget goes.
- `drop.py` never runs out. It times being ready to, leaves out keeping count, and does
  not time errors. `survive.py` refuses, but counts clauses and not bytes.
- `reserve` in `reserve.hew` is a stand-in for `make_room`. Nothing proves that what follows either has the
  memory, only that the list is not too long.
- What a longjmp out of half an allocation leaves in the heap was not tested.
- hewc compiles neither `fails` nor `within` yet. Both would have to be built.
- Nine programs, by one author, none of them a server.
