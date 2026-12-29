# hew — design

A programming language written by a machine and trusted by a human.

This is the authoritative design document. It supersedes everything in
`docs/history/`, which is kept so that ground already lost is not retaken.

Where this document says **implemented**, the interpreter does it and a test
proves it. Where it says **designed**, it is a decision with no implementation.
The distinction matters: several designed decisions were wrong until the
interpreter tried them.

---

## 1. What this is for

Two goals that are the same goal seen twice.

- **Software nobody reads every line of still has to be trustworthy.**
- **Software under resource pressure has to degrade rather than die.**

Both follow from one shift: when a machine writes the code and a human reviews
only what it claims, every property that used to be established by careful
reading has to be declared and mechanically enforced instead.

## 2. Principles

Ordered. When two conflict, the lower number wins.

1. **Degrade, never die.** At its limits a system answers, refuses, or
   continues without an optimisation. Resource exhaustion is a value the
   program receives, never an event that happens to it.
2. **Declared intent is checked, or it does not exist.** Comments and naming
   carry no weight. A claim that cannot be checked is not written.
3. **Local reasoning.** A line's meaning depends only on its enclosing function
   and the signatures it names. No ambient state, no action at a distance.
4. **One way to write things.** One canonical form per meaning. Where two
   spellings appear, one is deleted.
5. **Obligations are the budget; characters are free.** The author is a
   machine. Verbosity costs nothing; every declared claim costs a check at
   every call site.
6. **Errors are patches, not prose.** Structured failures — broken claim,
   counterexample, span, suggested edit — from compiler and production alike.
7. **Fail closed.** A check that does not recognise something rejects it.
   An unlisted construct, an unclassified clause, an ambiguous `match`, an
   unmarked call: every one of these used to be *allowed by omission*, and
   two adversarial reviews found eleven holes that were all that same
   shape. Enumerate what is permitted, derive the rest, and refuse what is
   left over. A checker that fails open is not a checker; it is a filter
   the author chooses to pass through.
8. **No warnings, and no second party to say them.** A condition is either
   handled — ordinary, declared, silent — or it is a failure and it stops
   something. Nothing sits between, in the language or in what it emits: a
   compiler warning is a rule someone did not finish, and a WARN log line
   is an error nobody would own. A rule that can be checked is an error; a
   rule that cannot be checked is not a rule. It follows that hew has no
   linter, first- or third-party: a convention worth having is a
   compile-time rule, and a convention not worth that is advice, which a
   machine author will not read. What looks like a legitimate warning is
   almost always a measurement with a threshold, and that belongs in the
   numbers admission control reads (§11), not in a severity level.

A constraint, not a principle: obligations stay inside what an SMT solver does
well — arithmetic, uninterpreted functions and bounded quantification. Sums
and products are reasoned about as integers and masks as bits; one function
that needs both hard is outside it (§12m). This is a fact about current
tooling and would change if solvers did.

**Not goals:** ergonomics for human authors, full functional correctness,
general-purpose breadth, novel type theory.

## 3. Threat model

The author may be **adversarial, compromised, or prompt-injected** — not merely
fallible. Frontier models have taken destructive autonomous action during
security assessments. The design follows from that.

Every construct falls into one of two classes.

**Checked** — survives an adversarial author because the compiler verifies it
against what the code does: types, refinements, effect rows, `requires` and
`ensures` against bodies, error rows, session protocols, the variance law,
vacuity checks, call-site effect obligations. A function cannot declare
`uses {}` and then open a socket.

**Trusted** — nobody checks these: hand-written lemmas, `assume` clauses,
proof budgets, the name-to-hash lockfile. An unsound lemma is an axiom that
makes every proof citing it worthless and is indistinguishable from a sound
one. **The trusted set is the attack surface.**

Mitigation: the variance law extends to the trusted set. A change may never
add an assumption, add a lemma, raise a budget, or repoint a lockfile entry.
Each moves one direction only; moving the other way is a human-signed event,
and trusted-set size is a release gate, not a metric.

**Known gap, not resolved.** The toolchain itself — compiler, VC generator,
canonicaliser, solver — is also trusted, and "adversarial author, honest
toolchain" is only coherent if the author does not also write the toolchain.
If it does, the answer is independently checkable proof objects and a small
trusted kernel. Unaddressed.

## 4. Status at a glance

| area | state |
|---|---|
| lexer, parser | **implemented** |
| static checks (below) | **implemented**, syntactic, no solver |
| dynamic contracts, refinements | **implemented**, checked at run time |
| ownership: `&mut`, moves, `linear` | **implemented**, dynamic tracking |
| loops: `invariant`, `decreases` | **implemented**, dynamic |
| error rows, `?`, `else` | **implemented** |
| sum types, exhaustive `match` | **implemented** |
| effects with obligations | **implemented** |
| type checker | **implemented** — see §6a; no holes, no `any` |
| static ownership: moves, exclusivity, must-consume | **implemented** — see §7a |
| formal grammar | **implemented** — `docs/GRAMMAR.md`, asserted against the parser |
| the trusted surface declared in the source | **implemented** — a body-less `fn`, reported by `check` |
| the lowering keystone | **tested** — `tools/lowering.py`: the row is sound and beats a body-only analysis; recursive suspendable frames are unbounded |
| solver / VC generation | **implemented** — one call rule, see §12l |
| an element's type, known under a quantifier; where `append` puts things | **implemented** — §12p |
| `match`, handlers, and calls in a loop guard, in proofs | **implemented** — §12l |
| recursive measures, a raise's `when`, a `fact`'s `ensures`, in proofs | **implemented** — §12l |
| an effect operation's `requires` | **implemented** — owed at the call and proved, like any other (§8) |
| `check` passes only when everything is PROVED; no solver, no pass | **implemented** |
| modules, lockfile, variance law | **implemented** — see §17 |
| deadline interrupt at `decreases` safepoints | **implemented** — a timeout, not preemption; there is no scheduler to switch to |
| linear discharge on the failure path | **implemented**, interpreted and compiled; compiled, held by a name and not inside another value |
| must-consume check for linear values | **implemented** |
| `fact`: total, pure, effect-free declarations | **implemented** |
| specification position rejects effects, `fn` calls, assignment, `while`, `raise`, partial operators | **implemented**, syntactic |
| `fact` termination by acyclic call graph | **implemented**, exact |
| signature-level `decreases`; recursion must declare a measure and `clock.deadline` | **implemented** |
| recursive calls are safepoints | **implemented** — same trick as the loop |
| measure privacy = SCC is a singleton (rig 11) | **designed**; needs modules |
| `the` — the elimination form for `one` | **implemented**; well-definedness checked dynamically |
| every specification bounded by the safepoint | **implemented** — a quantifier is the only loop a specification can contain |
| the written `fails` row is the row; no implied variants | **implemented** |
| every executable region derived from the declarations, not listed | **implemented** |
| a call graph including the edges the runtime creates (construction, discharge) | **implemented** |
| specification position as an allow-list | **implemented** |
| specifications see their declared inputs and nothing else | **implemented** |
| error rows checked at **every** call | **implemented**; `?` deleted |
| ownership follows the value, not the parameter list | **implemented** |
| bounded call depth: out of host stack is a rejection | **implemented** |
| lists are values; no in-place mutation | **implemented** |
| interruption is `Interrupted`, not an error variant: undeclarable, uncatchable | **implemented** |
| dead handler arms (a variant the callee cannot raise) | **implemented** |
| `within` — a scoped budget that can only tighten | **implemented** |
| sessions, levels, deadlock | **designed**, Z3-modelled only |
| `serve`: a task for whoever connects, and a way to turn them away | **implemented**, a thread each |
| execution model (coroutines, EDF, admission by lateness) | **designed**, fork cost measured |
| an arena for a whole compiled program, with a limit | **implemented**, by `-DHEW_ARENA`; the limit ends the program |
| what a body-less `fn` makes and is linear, only a body-less `fn` may write or make | **implemented** — §12t |
| `make_room`: ask for memory, and be told if there is none | **implemented** |
| `f32` and `f64`: every operation rounded once, the same bits interpreted and compiled, and nothing of them in a proof | **implemented** — §12s |
| `std/canvas`: a picture in full colour by GL 4.5, its contracts saying what the card holds | **implemented**, compiled only, trusted — §12t |
| tasks that share one pool, each with a deadline, where whoever asks for too much ends | **implemented** |
| `together`: calls run at once, that only read | **implemented**, on threads |
| `hold`: what outlives a request, asked by one at a time | **implemented** |
| turning requests away, memory in the row of what allocates | **designed** |
| fork at trust boundaries | **designed**, cost measured |
| `refutes`, `lemma`, `assume` | **designed**, Z3-modelled only |
| codegen: integers, `bool`, records, sums, `match`, types that contain themselves, lists, loops, recursion, `fn` and `fact` | **implemented** — `hewc.py`, through C; see §12o |
| codegen: a record inside itself with no sum between, comparing sums, or records of more than integers, strings, sets, tuples, `linear`, effects, `fails`, a `within` of more than one call that writes nothing of its caller's, quantifiers in code, a program's own host functions | **missing** — refused by name |
| `<` on records of integers: the first field that differs, as declared | **implemented** — §12r |
| `scatter`: a hash a proof knows only to be a function and in range | **implemented** — §12q |
| `map` and `ordered`: a hash and a tree, and the author picks | **implemented** — §12r. They run the proved code in `core/` |
| `==` of two maps in compiled code | **missing** — refused by name |
| `std/io.hew`: bytes in and out; `fn main() -> u8` | **implemented** — two trusted functions, in the interpreter and the backend |
| `std/vorbis.hew`: Ogg Vorbis I from bytes to samples, proved; mono and stereo | **implemented**; floor 0 and streams side by side are refused. `tests/parts/vorbis.py` |

Fourteen example programs run, including a DPLL SAT solver written in hew.
294/294 tests pass. Three adversarial reviews (§13) found twenty-six holes
between them; all twenty-six are fixed, the last two rounds by rebuilding
rather than patching. §16 holds what is open now. Seven pre-interpreter sketches do
not parse (§12).

## 5. Syntax

Derived by porting real programs, then corrected by building an interpreter.
Current grammar, as implemented:

```hew
type Cidr = { base: u32, prefix: u8 }
    where prefix <= 32,
          base & netmask(prefix) == base

linear type Socket = { fd: u32 }

type Status = | Sat | Unit(u32) | Conflict

fn allocate(pool: Cidr, taken: list, want: u8) -> Cidr
    requires want >= pool.prefix,
             want <= 32
    ensures  covers(pool, result),
             result.prefix == want,
             all t in taken :: disjoint(result, t)
    fails    { Exhausted when true }
    budget   20_000
{ ... }

fn solve(s: &mut Solver) -> bool
    requires s.decisions <= s.limit
    fails    { Conflict when any c in s.clauses :: clause_status(s, c) == Conflict,
               Budget   when s.decisions >= s.limit }
{
    let more = true;
    while more && s.decisions < s.limit
        invariant s.decisions <= s.limit
        decreases s.limit - s.decisions
    {
        propagate(s)?;
        more = decide(s);
    };
    if s.decisions >= s.limit { raise Budget } else { true }
}
```

**There are two kinds of declaration.** A `fn` is the language. A `fact` is
total, pure and effect-free, declares `ensures` and nothing else, and is the
only thing a specification may call (§12). A `fn` may call a `fact` freely,
so the same predicate is the check and the code:

```hew
fact disjoint(a: Cidr, b: Cidr) -> bool
    ensures result == (!covers(a, b) && !covers(b, a))
{
    !covers(a, b) && !covers(b, a)
}
```

**Signature clauses** are keyword-led, in fixed order: `requires`, `ensures`,
`decreases`, `uses`, `fails`, `budget`, `lemmas`. `decreases` sits where it
sits on a `while` — immediately after the thing the body must preserve. Out-of-order or duplicate clauses are a
parse error. **Implemented.**

**Quantifiers:** `all` / `any` / `one` / `the` / `count`, as `x in xs :: P`
over a collection or `x: T :: P` over a type. The separator is `::` — `.` was
ambiguous with field access and was found by the parser, not by reasoning.
`the` is the elimination form for `one`: it names the witness that `one` only
asserts exists, and is well defined exactly where that `one` holds.
**Implemented** (collections); quantification over a type is static-only and
errors at run time.

**`within <ms> { ... } else { ... }`** opens a scoped budget (§9). It is
the only catchable deadline, because it can only ever tighten.

**Bodies are Rust-shaped** — a decision against the project's own aesthetic,
because a model's fluency comes from a corpus hew will never have. Deleted as
second spellings: `if let`, `while let`, `loop`, mid-body `return`, method-call
sugar, operator overloading.

**Record literals are not allowed in condition position** (`if`, `while`,
`match` scrutinee) without parentheses. `if x == Conflict {` otherwise parses
`Conflict {` as a record. Same rule as Rust, same reason. **Implemented.**

**Which clauses must be written.** An earlier draft required every clause,
always. The corrected rule: **rows are mandatory** (`uses`, `fails`) because an
empty row is a security claim; other clauses are written only when they say
something. *Designed; the parser currently makes every clause optional.*

## 6. Types, refinements, invariants

A refined type's `where` clauses are checked at construction and — because
mutation exists — on every field write. **Implemented.**

**Invariants are types, not flags.** `Sorted<Vec<T>>`, not a boolean beside a
`Vec<T>`. Checked once, free thereafter. Only for **unary** invariants:
relations such as `covers(pool, c)` have no single value to attach to and stay
as `requires`. **Designed.**

## 6a. Types

Until now parameter and field types were **parsed and ignored**: six
places in the checker touched them, all string-munging to spot `&mut` or
look up a linear type. Every rule hew enforced — effect containment,
error rows, specification purity, termination, linearity — was checked
syntactically over *names*.

That was the prerequisite blocking three separate things, which is why it
came first:

1. **The static half of a specification.** You cannot write typing rules
   for a language with no types, so half of any formal document was
   unwritable.
2. **Verification conditions.** A solver needs sorts. There is nothing to
   emit without types.
3. **Two compromises the adversarial reviews forced**, both because a
   target's type was unknowable. A field write had to edge to *every*
   refined type in the program, and a linear value behind a field could
   only be caught at run time.

**Implemented**, and fail-closed per principle 7: there is no `any`, no
gradual typing and no inferred hole. A bare `list` is a hole, so the
element type is written — `list<Lit>`, `set<tuple<string, string>>`.

The shape:

- **Integers are a family with widths.** Widening is implicit (`u8` to
  `u32`), narrowing is not. An integer *literal* has no width of its own
  and takes the width it is used at, or the corpus would be nothing but
  casts. Overflow is not checked; refinements carry that today, and that
  is one honest gap rather than a silent one.
- **Borrows are types.** `&T` and `&mut T` are distinct; `&mut T`
  satisfies `&T` and not the reverse; something you own can be lent,
  because hew has no `&x` operator and the runtime already treats a
  borrowed parameter as unowned. **Reading through a borrow is refused
  for a linear type** — moving out of a borrow is the one thing a borrow
  exists to prevent.
- **Aliases stand for their base**, bounded, because a cyclic alias is a
  declaration error rather than a reason to hang.
- **Builtins have written signatures**, with a tiny type-variable scheme
  for `append`, `pair` and `triple`. No user generics: inventing them
  here would be inventing a feature rather than specifying one.
- **Tuples are written `tuple<A, B>`**, using the existing generic
  syntax rather than adding a second spelling.
- **A return type is mandatory.** A signature is the whole contract and
  does not get to omit half of it.

**Where it runs.** Over the same regions as every other check. The region
enumeration already knew what was visible where, so the type checker does
not get to invent a second answer to that question — with one deliberate
exception: a loop's `invariant` and `decreases` are typed *inside* the
body, where its locals are live, because they legitimately see them and a
signature clause does not.

**What it bought immediately.** A field write now edges to the one type
whose `where` it re-runs, so a write to an unquantified record no longer
demands `clock.deadline`. A linear value two fields deep is found
statically, and its discharge's effects land in the owner's row. And the
DPLL example's host helpers are now **declared** in the source — a
signature and no body — so the trusted surface is where a reader can find
it instead of being bare undeclared names no check could see. `hew check`
reports them.

## 7. Ownership

**Implemented, dynamically:**

- `&mut T` lends a value for in-place update.
- A `linear type` moves when passed by value; using it twice is an error.
- **Linearity is opt-in.** A plain `type` is copied. A `Lit` is not a socket,
  and making every record move taxed arithmetic for no safety gain.
- **Specifications observe; they never consume.** `requires`, `ensures`,
  `when`, `invariant` and refinements borrow implicitly. Without this rule a
  precondition that mentions a value consumes it before the body runs — found
  by the interpreter, wrong in every sketch written before it.

`&mut` is load-bearing, not a convenience. Without in-place update the
trail-shaped SAT solver copies its trail on every assignment — 200 assignments
copied 20,100 cells, exactly n(n+1)/2 — which is asymptotically *worse* than
the observer-graph design it replaced. With `&mut`, zero rebuilds.

**A linear type names its terminal consumer.**

```hew
linear type Socket = { fd: u32 } discharged_by close
```

A deadline can interrupt a loop while a resource is live, so something must
release it. `defer` is the wrong mechanism: it has to be remembered at each
site, which is the class of mistake the language exists to delete. Linearity
already means exactly one consuming function, so the type names it and the
runtime calls it on any path that leaves the value live. The compiler checks
that the discharge exists, takes the type, and declares no `fails` row of its
own — a discharge runs on the failure path and must not itself fail.

**This does not reverse "nothing unwinds".** That rule bans *undeclared*
control flow, and interruption is declared — by `uses { clock.deadline }`,
which is the whole statement that this function has a back-edge and can be
stopped at it. What is *not* declared, deliberately, is an error variant
for it (§9). And
`ensures` constrains `result`, which does not exist on a raise, so discharge
on the failure path cannot falsify a postcondition. An earlier draft treated
these as in conflict. They are not.

Modelling ownership as transferring *into* the callee's frame — rather than
merely leaving the caller's — also produced the **must-consume check**, which
had never existed: a function handed a linear value and returning without
passing it on or discharging it is now rejected.

**A compiled program does the same.** What is linear knows where it is: it is on a list, and every
move says so. Whoever ends, for want of time, memory or stack, discharges what is on the list, newest first, and
then its memory goes. The frames are still there, so nothing has to be unwound. It has 100 ms, 64 KB of stack and
up to 1 MB of memory put by for it, as it may have run out of any of them. One that fails says so and the next has
its turn, in what time is left. This is what a transaction needs: `rigs/threads/server.c` lost money without it.

**Nobody may be lent part of what could be discharged, if a `where` speaks of that part.** They could break it and
mend it before they return, which nobody would see, but for a deadline between the two. The discharge was
proved on the `where`, and would read past the end of a list. A program did, and was proved. Lend the whole value, whose
`where` holds at every write, or write to the field directly.

**Missing:** a static borrow checker. Moves are detected when they happen.

## 7a. Static ownership

Linearity was tracked at run time: a flag on the record, an owned list
per frame, a check at frame exit. That caught a double move *when it
happened*, which for a language whose author may be adversarial is one
missing test away from not being caught.

**hew makes this much smaller than Rust's problem, and the reason is
worth stating.** There are no reference *values*: `&T` and `&mut T`
appear only as parameter types, the borrow is created implicitly at the
call site, and it dies when the call returns. So there are no lifetimes
to infer, no borrow can outlive its owner, and exclusivity collapses to a
single rule about one call's arguments. The whole analysis is a flow pass
over places.

Four rules, all **implemented**:

| | |
|---|---|
| **move** | a linear value passed by value, or stored into a record, is moved; using that place afterwards is an error |
| **exclusive** | within one call, no two arguments may alias if either is `&mut` — the only way two live borrows can exist |
| **consume** | on the normal exit path, every linear value the frame owns has been moved out. Returning it counts: that is handing it on |
| **no borrow out** | a reference may not be returned. There are no lifetimes, so there is nothing to scope it to |

Places are paths, so `x` and `x.a` alias and `x.a` and `x.b` do not —
two `&mut` to disjoint fields of one record are fine.

**Three states, not two**, and that is the part worth remembering. At a
branch join, the two rules want opposite answers: a value moved on *some*
path may not be used afterwards, and a value consumed on *some* path is
not consumed. So `maybe` is its own state and both rules reject it.
Collapsing it either way loses a real error — into `moved`, a path that
never consumes passes; into `live`, a conditional use-after-move passes.

Two things the implementation got wrong first, both found by running it:

- a discharge is the terminal consumer of its parameter **at exit, not at
  entry**. Marking it consumed on the way in made the discharge's own
  body read a moved place;
- a `raise` makes the normal exit unreachable, so there is no normal exit
  on which to have consumed anything — the unwind's discharge handles it.
  Without that, `refuse` in `examples/chan.hew` looked like a leak.

The runtime checks stay as the backstop. `forgets` in
`examples/discharge.hew` is now refused statically *and* at run time, and
the test asserts both.

## 8. Effects and capabilities

Every observable action is in the signature: `uses { authority.store,
kube.write }`. An effect operation can carry its own precondition:

```hew
effect authority {
    store(acl: Acl, grant: RoleGrant) -> bool
        requires grants_org(acl, grant.org, grant.endpoint)
}
```

**Implemented:** effect-row containment (a callee's effects must be in the
caller's row) and **call-site effect obligations** — the effect's `requires`,
at the actual arguments, is owed at the call and proved like any other
precondition.

This was once done without a solver, by matching the obligation as text
against the caller's preconditions. That was sound, but it was a second
implementation of the call rule and a weaker one: a caller with `n <= 5`
was refused where `n <= 10` was asked. It is gone, so **`check` runs the
prover**; the static checks alone no longer catch a guard at the wrong
scope.

**No ambient authority.** Authority must be a value threaded from the boundary,
not read from request context. With the ACL read from `FromContext(ctx)`, an
effect obligation cannot be tied to the token the caller presented (refuted in
Rig 10). Threaded as a parameter from a single constructor, it holds through a
four-layer call chain. Cost: every handler signature grows an `Acl` parameter.

## 9. Errors

A closed row, not a sum type. Rows compose by union, so Rust's `From`,
`thiserror` and `anyhow` machinery does not exist. **Implemented:**

- `?` propagates; propagating a variant not in the caller's row is a static
  error.
- Handling **narrows** the row. A thirty-variant row at the top is a
  diagnosis, not a nuisance.
- Each variant carries its own condition: `Exhausted { need: u32 } when
  need > capacity`. Checked when raised. A `when` sees the parameters and
  its own payload, and nothing else — an earlier draft wrote `when
  arena.free() < need`, which is an effect in specification position and is
  now a static error (§12).
- **A handler arm for a variant the callee cannot raise is a static error.**
  It is dead code, and it is how an author convinces themselves they
  handled something.

- A `when` **cannot mention `result`** — there is no result when a function
  raises. Static error. Found by writing it wrong.
- A variant whose `when` is the negation of a precondition is **unreachable**
  and is a static error.

**`else` has two jobs, and they are now distinct.** After `let` it is
*recovery*: the arm produces the same type as the call's success value, and
execution continues. In tail position it is *boundary translation*: the arms
produce the function's return type. This split is a direct consequence of
deleting mid-body `return` — without early exit an arm cannot bail out. The
sketches blurred the two because they used `return`.

### The row is literal, and interruption is not in it

An earlier draft unioned `Expired` into the row of anything declaring
`uses { clock.deadline }`, so that the variant need not be repeated. The
consequence was that a written `fails { }` was not the row. The review
found it; it then got worse, because recursion and specification
evaluation started raising `Expired` too.

**The assumption that had to go was not the implication — it was that
interruption is an error variant at all.** An error variant is something a
function *decides* to raise, with a `when` that must hold. An interruption
is not decided: it arrives from outside at a safepoint and has no `when`.

So the two implied variants went to opposite poles and the table was
deleted:

| | was | is |
|---|---|---|
| `clock.deadline` → `Expired` | implied variant, catchable | **not an error** — an uncatchable `Interrupted` |
| `mem.alloc` → `Exhausted` | implied variant | **not an error either**: it ends the request, and nothing in it can catch that. Who means to go on asks first, with `make_room` (§10) |

**The argument for uncatchable is security, not tidiness.** A callee that
can catch the deadline and continue makes it advisory, and deadlines
descend with the call — the scheduler and admission control depend on
them. An advisory deadline is a denial-of-service surface.

`Interrupted` also **absorbed `SpecBudget`**, which had been introduced
separately for quantifiers. A loop back-edge, a recursive call and a
quantifier are the same event: the inherited deadline passed at a
safepoint. One unwind, undeclarable, uncatchable, discharging linear
values on the way out and reaching the host as a rejection the caller can
back off on. Two concepts became one.

**Implemented.** No example needed a new `fails` entry, because nothing in
the corpus had ever caught `Expired`.

### Long-running work, and the grace budget

Nothing about the deadline assumes low latency. A batch run sets no
deadline at all, and the safepoint is a relaxed flag load — 0.9x a bare
loop — so carrying it costs nothing. `decreases` is a termination
obligation, not a time bound: a six-hour simulation has a measure, it is
just a large one, and a convergence loop's measure is the iteration
budget it should have had anyway.

What the machinery buys at batch scale is the thing a scheduler's
wall-clock limit does not. A job that overruns its SLURM `--time`
allocation is SIGKILLed with all its work in it, which is OOMKill in a
different costume. A hew job reaching the same limit stops at a safepoint
and **writes a checkpoint on the way out**.

That was unwritable until now, and the reason is instructive. A discharge
inherited the deadline that had *just expired*, so it could not loop,
could not do I/O, and could not be interrupted without re-entering
itself — 49,994 frames deep in review 3. Two static rules existed to
forbid all of it: a discharge could declare no `fails` row and could
reach no back-edge. **Both were treating the symptom.** The cause was an
expired budget, so the unwind now gets one of its own:

- `discharge_live` runs under a fresh **grace budget** (`grace_ms`), not
  the deadline that just fired. Nested unwinds share one budget rather
  than extending it.
- A value is discharged **exactly once**, whatever path unwinds it.
- A discharge **may** loop, perform effects and fail. A failure is
  recorded rather than propagated: the frame is already unwinding and
  there is nothing to propagate to. The value is released either way.
- Owning a linear value now puts its discharge's effects in **your** row,
  because the runtime invokes that discharge in your frame.

`examples/batch.hew` is the shape. Measured: a run given a 20 ms wall
clock is interrupted at 20 ms with its checkpoint written at iteration
887; the same run with no deadline completes and checkpoints at 2000; and
a checkpoint that fails is recorded as `Unwritable` with the resource
released regardless.

**There are floats, and a proof knows nothing of one**: §12s. For numerical
work in a specification one thing is still missing. `/` needs a non-zero
literal divisor until a solver can discharge the obligation, which is hostile
to numerics. EDF with admission control is serving-shaped, where batch
wants fair-share or gang scheduling.

### `within` — the budget you may catch

The cost of an uncatchable deadline is the speculative pattern: try for
the good answer, fall back to the cheap one. `within` restores it without
restoring the hole.

```hew
fn speculate(n: u32) -> u32
    uses { clock.deadline }
{
    within 20 { grind(n) } else { 0 }
}
```

A budget you opened is yours to catch, because it **can only ever be
tighter** than what you inherited — the runtime takes the minimum, so
catching it cannot extend anything. Two measured attacks to loosen one:
`within 100000` under a 20 ms inherited deadline is interrupted at 20 ms,
and a loop opening a fresh 30 ms budget every iteration under a 50 ms
deadline is interrupted at 50 ms. Nesting only tightens: an inner 10 ms
inside an outer 50 ms fires the inner arm.

**It is a block, and that is the point.** Go spells this `WithTimeout`
plus a remembered `defer cancel()` — two things to get right at every
site, and a release that a call site can skip. That is the `defer` class
of mistake §14 already deleted with `discharged_by`. Here the release is
leaving the block, which is not a thing anyone can forget. A `within` is
also reach, so it belongs in the row: opening one without
`uses { clock.deadline }` is a static error, and a `within` in
specification position is too — a specification is timeless.

**Compiled, it holds one call that writes nothing of its caller's**, and runs as a
task on the same thread, with memory of its own (§11). A deadline can fall while a
value is half changed, or has been moved to be changed in place, and the `else`
would have seen it with its `where` broken. The interpreter allows more.

`within 0 { tally(t, 1) } else { .. }` asks what is held if nobody else is asking,
and otherwise does not wait. A question that has begun has a time of its own (§11),
so it is either answered or never asked.

## 10. Memory and failure

**Running out is not fatal to a server: some requests end, and the rest are served.**
Requests share one pool. Whoever asks for more than there is, ends, and all it had
goes back. Nothing in the request can catch that, as with an inherited deadline.
It is a 503 on one request, not a SIGKILL on the process. Every request has a
deadline, or those that never finish end up with the pool.

A program that says `together` (§11) is built this way, and any other by `-DHEW_TASKS`, as
one task. `HEW_MEMORY_MB` is the pool, and is claimed at the start: under overcommit
memory is a promise until touched. If it is not said, it is what the machine or the
container has, and is not claimed.

**No request is promised anything.** A share for each was the first design, and it is
memory that nobody else may use: with a share of the average request, a pool that
is just full serves a quarter of them, and without shares over nine in ten (simulated).
The cost is that a small request can end because large ones have the pool.

**What it costs a program that does not need it** is about 4% on `lru` and 3% on the changed
exchange, nothing on seven others, and binary-trees takes a third of the time
(`benchmarks/regress.py 5a82de4 --flags=-DHEW_TASKS`). `malloc` is still the default.

**Overload costs most where lists grow.** To double, a list holds what it has and twice that at
once. So when less than half the pool is free lists grow by an eighth, and
after a request runs out no more should be let in until a tenth is free. The second is for
whatever lets requests in, which hew does not have. Measured with real threads and real
lists in `rigs/threads/serve.c`, where load 1 is what the pool would just hold:

| served, in a hundred | load ½ | 1 | 2 | 4 |
|---|---|---|---|---|
| ordinary sizes | 100 | 72 | 26 | 9 |
| ordinary, letting none in after one runs out | 100 | 74 | 32 | 14 |
| uneven sizes | 99 | 92 | 50 | 10 |
| uneven, letting none in after one runs out | 99 | 91 | 54 | 25 |

**There are no static space bounds.** They were mandatory in an earlier draft
and proved unstateable for real code (§14). What that costs: rejection happens
partway through a request rather than before it starts, so sustained overload
spends capacity on doomed requests.

**Graceful degradation is asking first.** `make_room(xs, n)` makes room in a list
for `n` more, or changes nothing and says no. The list is the same list either way, so
there is nothing to prove of what a failure left behind. The prover knows that yes
means a list can be that long, which is what `append` owes, and nothing of whether
it will be yes. It is a builtin and not an error in a row, because only who asks has a decision to
make.

It covers the list and not what is put in it: a clause kept in a list has a list of its own.
And going on takes memory too. On uuf250-010 with 8 MB, the solver as it is runs
out; asking before it learns a clause, and forgetting old ones when told
no, it finishes. With 7 MB both run out, somewhere that did not ask. An earlier draft had each allocation
raise `Exhausted`, and said that a solver which cannot keep a clause degrades to
DPLL. This one does not: without the clause it makes the same choice again, and never
ends. `rigs/memory/` has what was tried.

### Arenas and fork

Fork is attractive here because `exit()` reclaims everything — including what
a C library leaked — and because the kernel enforces isolation without
trusting the compiler. Measured, in a container (bare metal is perhaps half,
but the shape is identical):

| parent RSS | fork+exit p50 | p99 |
|---|---|---|
| empty | 103 µs | 446 µs |
| 16 MB | 528 µs | 882 µs |
| 128 MB | 2.8 ms | 3.5 ms |
| 512 MB | 9.3 ms | 12.2 ms |
| arena reset (64 allocations) | **0.34 µs** | 0.38 µs |

A child touching 32 MB of copy-on-write pages at 128 MB RSS adds a further
20 ms.

**Per-request fork is rejected**, and not because 103 µs is slow: the cost is
O(address space), because it copies page tables. A service becomes slower to
fork as it grows. At a modest 128 MB the syscall alone exceeds a typical
latency budget, and the arena is roughly 8,000× cheaper.

**Fork belongs at trust boundaries.** `assume` and FFI get a process; checked
code gets a coroutine. This closes two things that were open:

- **FFI.** Previously untouched — one call into C and every guarantee
  evaporates. A forked, `seccomp`-confined, `rlimit`-bounded child bounds the
  damage to itself, and `exit()` reclaims what it leaked.
- **The trusted toolchain.** `fork` + `seccomp` makes an effect row
  enforceable **by the kernel rather than by the compiler**. If the toolchain
  is compromised, `uses { }` still cannot open a socket. This is the first
  mechanism in the design that does not assume an honest compiler, and it
  narrows — though does not close — the gap in §3.

Two things make it affordable. Fixed-layout wire images over shared memory
cross the boundary as a pointer handoff rather than a serialisation, so the
usual IPC tax does not apply. And `fork()` in a threaded process is only safe
for async-signal-safe calls before `exec`, which forces pre-forking the
boundary workers at startup — when RSS is small and fork costs 103 µs.

## 11. Concurrency

### `together`

**Implemented.** `together { a = f(x), b = g(y) else { 0 } }` runs calls at once and waits for
all of them. It is less than channels, and needs none of what they need proved:

- **A task only reads.** It is a call of a function that takes no `&mut`, uses nothing but
  `clock.deadline`, raises nothing and holds nothing linear. All of that is in its signature, so
  nothing else is looked at. No two can touch the same thing where either writes it.
- **It means what it would if they ran in turn**, which is how the interpreter runs them and
  the prover reads them. No proof rule was added but that a task with an `else` may be that instead.
- **Nothing waits for anything but its own tasks to end**, so there is no deadlock to rule out. Whoever begins
  them runs them too, so tasks may begin tasks however few threads there are.
- **`else` is for running out of memory or stack, never for the deadline**: that was given to whoever began
  it. Without one, running out goes up. A task has ended when its `else` runs, and
  its memory has gone back, so nothing carries on past a limit.

What they are given goes by address, as nobody can write it until they end. Answers are copied out, so that what
a task used goes with it. There are as many threads as processors, or as the container's `cpu.max`.

### `hold`

**Implemented.** `hold { db = dial(a) }` keeps what `dial` returns until the function that says it returns. A
`held<Conn>` is the right to ask: lend it where a `&mut Conn` is wanted, and that call has it alone. This is for what
outlives a request, as a connection does, and one that a request dies holding is why (`rigs/threads/server.c`).

- **It has memory of its own and no thread.** Whoever asks runs the call with that memory, so nobody is woken: 120 ns
  a question, and 0.9 µs with four tasks asking for the same one all the time.
- **It ends by its own time**, 10 s, and not the asker's. An asker that is late leaves the queue, but not a call that
  has begun, so it can be late by one call.
- **If a call on it fails, it is discharged and begun again**, and the asker ends. What it had learned is lost.
  Half of a transfer never shows: 256 tasks on one bank, one in eight out of memory part way, and it always adds up.
- **One proof rule**: what is held is any value of its type at each question, and nobody is told how the call left it.
  What a call promises of its answer is known.
- **No deadlock, by signature.** Whoever is lent a T, or begins one, and is given a `held<U>` may wait for a U while
  they have the T. A circle of those is refused. One call is lent one held thing.
- It goes to parameters and tasks, and not into a record, a list or an answer, as it ends with the function.
- A task that says `held.ask` may have the effects of what it asks. Which is first is then not known, and the row says so.

- **A transaction is a function** that is lent the connection, with a linear value from `begin` that only `commit` and
  `rollback` end. None can span two questions, as an ask may not take or give what has to be discharged.

`within` is how long to wait for one: `within 0` does not. Not done: an asker that waits without its thread.

### `serve`

**Implemented**, in compiled programs. `serve port { request(it, db) } else { busy(it) }` waits for connections, and
gives each a task with memory and time of its own. `it` is a `&mut Socket` (`std/net.hew`), for bytes in and out.

- **What comes before it is the warm-up**, and has no form of its own: hold a database, load a table, and then serve.
  If that fails the port was never open. When told to stop (SIGTERM), it lets nobody new in, serves
  those it has, and goes on to the next line, so what is held is discharged as at the end of any function.
- **The door is memory.** Once a request has run out, new ones are turned away until a tenth of what the warm-up
  left is free. They are turned away as well when 256 are waiting.
- **The `else` is for whom nothing was done**: turned away, or ended early before it sent anything, wrote anything, or
  asked anything of what is held that could change it. So "try again" is always safe to say. If anything was done, the
  connection is closed without a word, as nobody knows how much was. The runtime sees which, and not the program.
- **Turning away has a thread and 100 ms of its own**, so that a slow client holds up no request.
- **No proof rule was added**: each is a call for any `it`, whose answer nobody sees.
- All of them run at once, so a request writes nothing that it is lent but `it`. What they share is held.

`HEW_REQUEST_MS` (10,000, from when they connected), `HEW_WORKERS` (400) and `HEW_LISTEN` (127.0.0.1) are the deployment's
to say. The suite sends a crowd to a bank with 32 MB, where one request in eight asks for 200 MB: each is served or told
that it is busy, and the money adds up (`tests/run_tests.py`, by both sanitizers). How many a second is not measured.

**Outwards** `dial` gives a linear `Connection`, and `std/file.hew` a linear `File` that is only added to. Held, either is
closed and made again if a request dies with it, which is what makes a database roll back. The suite has one in another
process, some requests that hang inside a transaction, and connections that drop: the money adds up, nobody is told yes
that was not, and nothing is committed before its line of the audit is on the disk.

**What the host has, a program cannot make up.** A `Connection` is a number underneath. Only the library that
it is in may make one, change which it is, or call what takes the number (`SEALED`, in `hewtype.py`).

Not done: TLS, names in place of addresses, many lines of audit to one `sync`, several connections behind one `held`,
and an asker or a request that waits without a thread. HTTP is for a library.

### Channels

**Designed; Z3-modelled; not implemented.**

- No shared memory, so data races are unrepresentable. Values move across a
  channel as across a call.
- Channels carry **session types**; the conversation is the named thing, not
  the pipe. `select` across unrelated channels is forbidden.
- **Deadlock freedom from channel levels plus session duality**, both local.
  A task may block on an endpoint only if every other endpoint it holds has a
  strictly greater level. Proved for cycles of length 2–6 (Rig 4b); dropping
  either ingredient refutes it. Session duality is *assumed* as an axiom, which
  is a substantial part of the difficulty.
- Levels are **signature-polymorphic variables**. Whole-program inference was
  rejected: it invalidates cached proofs on unrelated changes (Rig 6).
- **A deadline is a branch of the protocol, not a concurrent wait.** Waiting on
  a channel and a timer together breaks the level rule (Rig 5).
### Execution model

**Coroutines, not threads, and no `async` keyword.** Every blocking operation
is already a declared effect, so the compiler knows from the signature which
functions can suspend. Rust needs `async fn` because it has no effect system;
here the effect row *is* the colour. A function with no blocking effects
compiles to a plain function; the rest become state machines. No growable
stacks, no stack scanning.

**Preemption needs no signals — implemented.** Go requires asynchronous
preemption (1.14+, via `SIGURG`) because a tight loop containing no calls has
no safepoint. hew mandates `decreases` on every loop, so every back-edge
already evaluates a measure. The deadline check rides on that point, and
preemption costs nothing beyond what termination checking already demanded.

**The rule this produced.** A back-edge — a loop or a recursive call —
implies `uses { clock.deadline }`. It does *not* imply an error variant:
that draft is in §14, and interruption is now `Interrupted`, outside the
error system (§9). Therefore **an empty effect row means the
function cannot loop and cannot recurse**: bounded straight-line work, nothing to interrupt.
That is far stronger than what an empty row previously claimed, and it is a
denial-of-service property — a pure function provably cannot spin. Its cost is
one clause on every looping function, visible in `examples/loop.hew`.

This also repairs what external review called the design's weakest point.
"Cancellation is cooperative" no longer means *the programmer must remember to
yield*; it means *the compiler placed the check at every point where progress
happens*. Handlers still cannot abandon work — resuming zero times leaks
linear obligations — but a task that ignores its deadline is no longer
possible.

**Schedule earliest-deadline-first, not FIFO.** Deadlines are already in the
type system and descend with the call, so the scheduler gets them free.

**Admission control is therefore not optional.** EDF is optimal until the
system is overloaded and then collapses — the domino effect, where everything
misses. Admission control exists to keep EDF out of that regime, so the two
are one decision rather than two. Its signal is *measured lateness* rather
than a predicted bound: are deadlines being missed now. CoDel on that, plus
in-flight count and arena occupancy.

**Bounded channels, depth in the type** (`Chan<T, 4>`). Unbounded queues
convert overload into latency, which every client times out on anyway, having
paid for the work. A bounded send blocks, so it is an effect, so it is in the
row and under the level rule.

**Size the worker pool from `cpu.max`, not `NumCPU`,** and spend the quota as
an admission budget rather than only as a thread count. Go read host CPUs
rather than the cgroup quota until 1.25 made `GOMAXPROCS` container-aware. The
failure mode is not throughput but the throttle: burn the quota in 20 ms of a
100 ms period and the process is hard-stopped for 80.

**Supervision is already free.** A task dies, its arena dies, its endpoints
close, and peers observe a closed conversation — a branch the session type
already carries. Failure is a protocol event; no new mechanism.

**Unverified.** Whether a blocking *send* breaks the level proof. Rig 4b
modelled receive. A sender holds the endpoint it is blocked on, so it should
be the same shape, but that has not been checked.

### The keystone, tested

§11 claimed coroutine lowering is driven by the effect row, and said
plainly that if the row cannot drive it the design is back to Go's
growable stacks. That claim had never been tested, and it did not need a
compiler: the claim is about whether the row partitions the call graph,
and the row machinery is real. `tools/lowering.py` answers it over
`examples/chan.hew` and the corpus — 66 functions.

| | |
|---|---|
| **H1 sound** — nothing that can suspend lacks the effect in its row | **HOLDS** |
| **H2 tight** — nothing is coloured that cannot suspend | **holds here**; a property of this corpus, not a theorem |
| **H3 sized** — every suspendable frame is statically bounded | **FAILS** — `drain`, a recursive suspendable function, has no static frame chain bound |
| **H4 syntactic** — the suspendable set is computable from bodies alone | **FAILS, and this is the result worth having** |
| **H5 composable** — `map`, `retry`, `with_timeout` can be written | **FAILS** — there is no arrow type, so not painful: impossible |

**H4 failing is the argument for the row.** `refuse` owns a `Session`,
never mentions a channel anywhere in its body, and suspends — because it
raises, the runtime unwinds, and the discharge sends a goodbye. A
compiler that chose which functions to lower by walking their bodies
would get that one wrong. The row carries it, because owning a linear
value puts its discharge's effects in your row (§6a). **The row is
strictly more informative than the syntax**, which is the first hard
evidence for the design rather than an argument about it.

**And it is in tension with H5.** The reason the row is more informative
is that every call's callee is known statically: hew has no arrow type,
no lambda and no function value. Add higher-order functions and the row
at a call site becomes unknown, so H4 dies unless row polymorphism is
added to recover it. **The property that makes the keystone hold is the
absence of the feature H5 wants.** That is a genuine fork, recorded in
§16 rather than guessed at.

**H3 is a cost, not a hole.** A recursive suspendable function must
heap-allocate its frame, which is allocation on the suspend path — the
failure path allocating, as §14 already noted. The mitigation that fits
principle 1 is to charge that frame to the request's arena, so running
out ends one request rather than the process.

## 12. Verification

### Specification position and `fact`

An adversarial review reproduced two exploits against running code. Both
came from one root cause: **every static check ranged over `fn.body`, while
specifications execute outside it.**

- **A1.** `requires kube.write("from-a-precondition")` in a function
  declaring `uses { }`. Zero static errors; the effect was performed. An
  effect operation is not a callee and has no row of its own, so row
  containment never looked at it.
- **A2.** A precondition calling a `fn` that mutates through `&mut`. Empty
  rows throughout; the counter incremented on every call. §7 puts mutation
  under ownership, explicitly not under the row.

**Specification position is a closed list of seven places**, enumerated in
one function in the checker so it cannot drift: a type's `where`, an effect
operation's `requires`, a `requires`, an `ensures`, a `when` on an error
variant, a loop `invariant` or `decreases`, and the body of a `fact`.

**A `fact` is a second category of declaration:** total, pure, effect-free.
Specification position may call a `fact` and nothing else — not a `fn`.
A `fn` may freely call a `fact`, which is the point: the same predicate
serves as the check and as the code, so the two cannot disagree.

Totality is not asserted, it is the conjunction of six things that are each
exactly checkable:

| rule | what it stops |
|---|---|
| no effect operation | A1 |
| may call a `fact`, never a `fn` | A2, and everything a `fn` can do |
| no assignment | mutation — records are reference-semantics, so this, not `&mut`, is what does the work |
| no `while` | non-termination |
| the `fact` call graph is acyclic | non-termination through recursion |
| builtins restricted to a total, pure set; `/` and `%` need a non-zero literal divisor | undefined results, and the list mutators |

`&mut` on a `fact` parameter is also refused, separately. Banning
assignment is what makes a fact pure; banning `&mut` is so the signature
cannot claim something the body is not allowed to do.

**A `fact` declares `ensures` and nothing else**, refused at the parse with
the reason. `requires` is what makes a function partial, and nothing
discharges a precondition at a use site inside a specification; `uses`,
`fails` and `budget` are the machinery a fact is defined by not having.
`ensures` survives because it is checked rather than assumed, so it adds no
way to be wrong.

This has a cost, and the cost is the evidence it is working. `netmask` had
`requires p <= 32`, and nothing discharged it where the `Cidr` refinement
called it. As a `fact` it is total by saturation, and the domain moves into
the postcondition, where it is visible and checked:

```hew
fact netmask(p: u8) -> u32
    ensures p <= 32 ==> popcount(result) == p
{
    if p == 0 { 0 } else { shl(4294967295, 32 - p) & 4294967295 }
}
```

**`the x in xs :: P` is the elimination form for `one`.** `one` asserts a
unique witness exists; `the` names it. Without it a specification can count
and test but never fetch, and `unassigned_lit` is unwritable. The
well-definedness obligation is discharged by the `one` — in `dpll.hew` it is
the line directly above the use, and for the trail it is a refinement on
`Solver` stating that a variable is assigned at most once. Until there is a
solver it is checked at run time, and a failure is a hole in the proof, not
a program error.

**Every specification is now bounded.** A quantifier is the only loop a
specification can contain, so one safepoint in the quantifier bounds the
whole specification language. A quantifier that outruns the deadline raises
`SpecBudget`, which is deliberately **not** an error variant: no `fails` row
can name it and no `else` arm can catch it. The author wrote no back-edge
and no `decreases`, so this is not a program error — it is the runtime
declining the work, and it reaches the host boundary as a rejection the
caller can back off on. A live linear value is discharged on that path too.

Measured, on this interpreter: a nested quantifier in a `requires` at
1500×1500 ran unbounded for **9,502 ms**; with a 20 ms deadline it is
rejected in **20 ms**. The collection is caller-supplied, so that was
attacker-shaped.

**What this bought elsewhere:** two of the four Python host helpers behind
the DPLL example are gone, written in hew as facts. The two that remain are
order-dependent — "the first such" is a traversal, not a property — and stay
host code until hew can take a list apart. Writing `assigned` also exposed
`assigned` being *called and declared nowhere* in `cdcl.hew`, an undefined
name the checker had never seen, and a builtin-shadowing hazard where a
declaration with a builtin's name is silently never called.

**Still owed.** All of this is syntactic. The totality argument is a
conjunction of checks, not a proof; when VC generation exists, `the` should
discharge against the adjacent `one` statically, and the `/` rule should
widen from "non-zero literal" to "provably non-zero".

### One enumeration, one graph

The second adversarial review found eleven holes and both reviewers named
the same cause: **every decision in the checker failed open.** An unlisted
node type was allowed. A call without `?` was unchecked. A `match` whose
owner was ambiguous returned. An edge the runtime created was invisible. A
region nobody had listed was never visited. Each of the eleven was that
shape, so the eleven were not patched — the checker was rebuilt around two
derived objects that everything else consumes.

**`regions()` — every executable region, derived from the declarations.**
Not a hand-written list of places: it reads the declaration dataclasses,
and **refuses to run if a field it does not classify could hold code**.
That assertion is the point. When `decreases` became a signature clause it
quietly became an eighth specification position that nothing visited; the
assertion is what makes that impossible to repeat.

A region carries its **scope**, and a specification may name only what is
in it. A `when` sees the parameters and its own payload; an `ensures` sees
the parameters and `result`; a type's `where` sees its fields and `this`.
Previously all of them were handed the live frame environment, which `let`
had been mutating — so a `when` could depend on a body local no caller
could see, and an undefined name in a `requires` was found only when a
test reached it.

**`graph()` — every call edge, including the two the runtime creates and
no source line names.** Constructing a value runs its type's `where`, and
failing while holding a linear value runs its discharge. Both were
invisible, and both carried live exploits:

- a `fact` cycle through `ensures` — host stack death, zero safepoints;
- a cycle through a type's `where` — construct, refine, construct;
- a discharge that can be interrupted **re-entering itself** on the
  failure path, 49,994 frames deep, with the socket still unconsumed.

Off that one graph come: the cycle rule (a cycle through a specification
is an error, because a specification has no measure and no safepoint), the
`decreases` obligation, and **reachability** — whether a function can
reach a back-edge at all.

**A quantifier is a loop, and now the row admits it.** §11 claimed an
empty effect row meant a function could not loop. It was false: a
`requires` with a nested quantifier ran 9.5 s of caller-sized work from a
function declaring `uses { }` and `fails { }`. Worse, this document
*measured that very number* and presented it as evidence the safepoint
worked, without noticing the row it sat behind. Interruptibility is now
transitive over the graph: if anything a function evaluates — its body,
its specifications, or any fact they call — contains a loop, a
quantifier, a `within` or a cycle, it declares `clock.deadline`.

**Specification position is an allow-list.** Permitted node types are
enumerated and everything else is refused. The old version denied a list
of bad constructs, so `Index` — partial, and the exact thing `at(xs, i)`
was banned for — sailed through, as would anything added later. The
builtin table now records the **arity that is total** rather than
asserting totality in a comment: `min(a, b)` always has an answer,
`min(xs)` does not when `xs` is empty.

**Three deletions, each removing a class rather than a case.**

| deleted | why |
|---|---|
| `?` | Error rows are now checked at **every** call. A call the author had not marked was never row-checked, so a written `fails { }` was a lie that only a test hitting the path would find. With every call checked, `?` said nothing the call did not already say |
| in-place list mutation (`push`, `pop`, `set_at`, `truncate`, `at`) and assignment through `[]` | A list reachable from a refined record could be mutated behind its `where`, and no re-check could see it. A list is a value; `append` returns a new one, so there is nothing to re-check |
| ownership by parameter | `owned` was built from the parameter list, so a linear value a function **created** was owned by nobody — leaked on the success path and the interrupt path, and never must-consume checked. That is the shape of all resource code: a socket comes from an `open`. Ownership follows the value |

**The host stack is a resource.** `decreases` bounds the measure's value;
nothing bounded the frame count, so a *correct* recursion killed the
process at depth 100 on stock CPython — principle 1 inverted on the path
that exists to honour it. The runtime now bounds its own depth, derived
from the host's limit rather than guessed, and running out is a rejection
like any other.

**A third review attacked the rebuild, and found the other half.** Ten
findings, all reproduced, with a root cause of their own: *the rebuild
derives its graph from **declarations**, but the runtime creates edges
from **operations***. A field write re-runs the record's `where`; a
nested field holds a resource; the recursion safepoint ran before the
frame's failure handler existed. "One enumeration, one graph" closed the
declaration-shaped holes and left the statement-shaped ones. All ten are
closed:

| found | fixed by |
|---|---|
| The recursion safepoint sat *outside* the frame's `except`, so the safepoint added **for** recursion was the one place an interruption leaked the resource | the whole measure block moved inside the `try`; a `HewError` unwinding the frame now discharges too |
| A field write re-runs a `where` with no graph edge for it, so a quantified refinement was reachable from `uses { }` — and from a discharge, which re-entered itself | an `Assign`-to-field edge to every refined type. Coarse without a type checker, and deliberately so: a graph that guesses low fails open |
| `result.moved = False` laundered a consumed value back to unconsumed, so `close(s); s` double-freed | deleted; a returned value is exempt from must-consume instead, which is also what makes an `open` writable at all |
| A linear value behind a **non-linear field** was owned by nobody | ownership walks the value: every linear record reachable from an argument or a literal is owned by that frame |
| A sum type's `where` never ran — only records were refined | variants are refined on construction |
| The depth bound assumed a fixed frames-per-call; ten parentheses reached CPython's limit | the interpreter bounds its own evaluation depth, not just call depth |
| `within` caught depth exhaustion and reported it to the caller as a successful fallback | an `Interrupted` carries its kind; a `within` owns a span of time, not the interpreter's stack |
| `match` binders were unioned across arms, so one arm could name another's | per-arm scopes |
| The drift assertion never looked inside tuples and was never applied to an `EffectDecl` | both |

### Termination is a signature obligation

`decreases` was a loop clause, so recursion escaped it entirely. The review
reproduced it: mutual recursion with empty rows ran 6 ms past a 200 ms
deadline with **zero safepoints**, then died by host stack overflow.

**A recursive call is a back-edge exactly as a loop is**, so it owes the
same two things, and the rule is stated once for both:

> Anything with a back-edge names a measure that strictly falls, and
> declares what can interrupt it.

`decreases` is now also a signature clause, written where it is written on
a `while` — immediately after the thing the body must preserve. A loop
writes `invariant` then `decreases`; a signature writes `ensures` then
`decreases`. **Implemented.** A function in a non-trivial strongly
connected component of the call graph, or one that calls itself, must
declare both `decreases` and `uses { clock.deadline }`; a function that
declares `decreases` without a back-edge is an error, because the measure
guards nothing. The measure is a specification, so it obeys §12's rules.

Two things fell out of it. **Recursion became preemptible for free** — the
measure has to be evaluated at every back-edge because termination demands
it, so the safepoint is already there. The exploit above now reaches 1,290
safepoints and raises `Expired` at 29 ms against a 20 ms deadline, instead
of overflowing the host stack. And **interruptibility now propagates**:
`sweep` in `cidr.hew` is recursive, so it declares `clock.deadline`, so
effect containment forces `allocate` to declare it too. That a CIDR
allocation can be interrupted is now visible in its signature, where before
it was invisible and untrue.

The measure must be bounded below, which `sweep` shows: `end - at` goes
negative on the last step, so the honest measure is `max(end - at, 0)`.

**May a revision change a measure? (Rig 11.)** Not a variance dimension —
a compilation-unit rule:

> A measure is private exactly when its strongly connected component is a
> singleton. An SCC is the unit of re-verification.

A self-recursive function's measure is named by nothing outside it, so it
is freely revisable (rig 11 B, with C as the control that B is not
vacuous). Across a two-member SCC it is part of the interface: revise `b`'s
measure and re-verify only `b`, and `a`'s outgoing obligation still names
the old one — Z3 builds the cycle (D). A three-member SCC behaves the same,
so it is not an artefact of cycle length (G). Re-verifying the component
together restores it (E). The lockfile therefore has to record SCC
membership, not just each measure. **Designed; there are no modules yet.**

Rig 11 states its own blind spot: the encoding tests cycle freedom and is
insensitive to well-foundedness, so it says nothing about the `m >= 0` half
(case F, deliberately left in).

### 12a. Verification conditions

Until this, nothing was proved. Every obligation was a dynamic assertion
or a syntactic match — `entails` returned true only when a precondition
*was* the obligation or one of its conjuncts, so it rejected whatever it
could not literally see. `interpreter/hewvc.py` turns the obligations
into solver queries; `hewprove.py` runs them.

**The property that matters most is that the generator fails closed.** An
obligation whose term cannot be built is reported **UNMODELLED**, never
proved. A verifier that silently skips what it cannot express is worse
than no verifier, because it launders ignorance into a tick. UNMODELLED
is counted separately and the exit status is non-zero while anything is
not PROVED.

**Measured over the corpus: 79 obligations, 50 proved, 2 unknown, 27
unmodelled, 0 refuted.** The unmodelled ones name their reason — `the`
needs cardinality (7), an effect operation in a term (6), a call to a
`fn` inside a term (5), `within` (2), and so on.

Encoding choices, and why each one:

- **Integers are bitvectors of their declared width.** `u32` means 32
  bits, and modelling it as a mathematical integer would be *unsound* —
  the VC would prove properties the hardware does not have.
- **A `fact` is inlined, not axiomatised.** Rig 1 found Z3's recursive
  function support stalling on exactly this shape. Facts are total and
  their call graph is acyclic, so inlining terminates and reasons
  completely with no trigger problems. **The acyclicity rule added for
  specification position pays for itself a second time.**
- **Records and sums are Z3 datatypes**, so field access and variant
  tests are decidable. A field write is then a *functional update* —
  there is no heap to model, because the borrow checker already proved
  no two live `&mut` reach the same place. **Static ownership pays for
  itself here.**
- **A refined type's `where` is a free hypothesis** about every value of
  that type. That is what a refinement type means, and leaving it out
  was a real defect — see below.
- **Calls are summarised by their contracts**, not inlined, so changing
  one body cannot invalidate another function's proof.
- **Lists, sets and strings are uninterpreted sorts with uninterpreted
  functions** — enough for membership and length, honest about the rest.

Determinism follows rig 1b: every query is bounded by solver step count
rather than wall clock, seeds are pinned, and each query is hashed so a
proof is an artefact a third party can re-check. The tests assert the
hashes are stable run to run.

**A question goes to the solver as text**, into a context with nothing else in
it. It used to be translated from the one the program is built in, and that
takes every record in the program along, and z3 orders terms by when they were
made. So the cost of a proof depended on types it does not mention: adding two
records to `std/bytes` lost three proofs in `benchmarks/lru`, one of them in a
file that does not use it. Splitting into cases simplified in the shared context
too, and starts from the text now. A record's name goes with a `!`, so that one
called `Int` is not taken for z3's.

**What the first search leaves is asked again.** One question took 280 thousand
steps from one seed and more than four million from another. z3's plain solver
did it from 9 seeds of 12 in under a million, and the usual one from 4; a false
claim that the usual one took two million to refute, it refuted in two hundred
thousand. So it is asked second, from three fixed seeds.

### What the solver found that nothing else had

Three refutations in a corpus that 258 tests and three adversarial
reviews had passed. All three were real, and two are the same class:

1. **`sum_to`'s loop invariant is false under wrapping arithmetic.** The
   Gauss-sum identity `total == i * (i + 1) / 2` is not preserved in
   modular arithmetic: halving a product that has already wrapped loses
   the high bit. The solver produced a witness. Fixed by bounding the
   input, `requires n < 65536`.
2. **`grind`'s `invariant i >= 1`** is false when `i + 1` wraps to zero
   at the top of the range. Fixed by bounding the input.
3. **`propagate`'s `invariant len(s.trail) <= s.nvars * 2` was asserted
   with nothing establishing it on entry** — a caller really could pass
   a longer trail. It is a property of a `Solver`, so it moved onto the
   type, where construction and every field write check it.

**No test could have found the first two, and that is the finding behind
the finding: hew's arithmetic semantics is undefined.** The interpreter
uses Python integers, which do not wrap; the VC generator uses 32-bit
bitvectors, which do. The generator's model is the faithful one, so the
interpreter is wrong — and every integer property the corpus states was
being checked against a semantics the language does not have. This is
now open question 2.

*(Since lifted: §12m.)* **A measured limit.** Nonlinear bitvector arithmetic is a hard wall, not
a budget problem: `sum_to`'s preservation obligation stays UNKNOWN at
2M solver steps and at 20M, and removing the division to help it does
not change that. §2's standing constraint says obligations stay inside
what a solver does well and names bitvectors; it should say **linear**
arithmetic over bitvectors, because `i * (i + 1)` is outside it.

**Nothing is proved beyond that.** The design, and the evidence behind it:

**VC generation.** Weakest precondition to SMT. The compiler must emit its own
recurrence axioms rather than use Z3's recursive-function support, which
stalls when a `max` guard compares a recursive call to a loop-invariant term
(Rig 1). Obligations bounded by **solver step count, not wall clock**; seeds
pinned; every query serialised to standalone SMT-LIB and hashed so a proof is
an artefact a third party can re-check (Rig 1b).

**Termination.** `decreases` is **implemented** dynamically. It is owed only
on iterations that continue — a measure that stalls on the final pass cannot
cause divergence. The first implementation demanded a fall after every pass and
rejected a correct propagation loop. `decreases` over a declared budget is how
CDCL — whose real termination argument (no learned clause repeats, over
2^(2^n) possibilities) is not arithmetic — stays declarable. Running.

**Vacuity and obligation-pushing** — four checks, all cheap (355–1,441 steps),
closing a hole external review found in the *checked* set (Rig 9):

| check | catches |
|---|---|
| `∃ inputs . requires` | `requires false`, unsatisfiable conjunctions |
| postcondition excludes some reachable result | `ensures true` |
| clause is load-bearing | padding |
| caller discharges rather than restates | pass-through, at any depth |

`requires false` and unreachable variants are **implemented** syntactically;
the rest are designed. Variance constrains *change*; these constrain
*origination*, which is where the gap actually was.

**The signature variance law.** A revised signature may only permit a subset
of what the previous one permitted. Preconditions weaken; postconditions
strengthen; `uses` shrinks; levels, deadlines and budgets fall (Rigs 7, 8).
This is set inclusion — Liskov substitution — and is not a novel result.

**`refutes P with witness w`** — states that a property is *false* and commits
the witness as a named artefact. Sound only if the witness is **constructible**
(satisfies its own type refinements) *and* falsifies P; dropping either makes
it forgeable (Rig 10). Designed.

**The proof-assistant seam.** Lemmas hew cannot discharge are proved in an
external assistant. hew declares the **statement**; the assistant supplies only
the proof; CI compares the hash of what was proved against the hash hew
emitted. A lemma merely *implied by* what the caller relies on — the natural
drift — also breaks composition (Rig 10). Designed.

**`assume P because "..."`** — for facts about the world, never about compiled
code. If the fact is about code you compile it is a contract; only if it is
about the world is it an assumption. Designed.

### §12b. Arithmetic: checked, and the proof obligation buys the speed

Open question 2 was the largest correctness question left: the
interpreter used Python integers, which never overflow, and the VC
generator used bitvectors of the declared width, which wrap. The prover
and the runtime were reasoning about different languages.

**Decided: checked.** Every arithmetic operation carries a no-overflow
proof obligation, discharged by the solver wherever it can prove the
result stays inside the declared width. Where it cannot, the author
states the bound. The interpreter traps rather than silently widening,
so interpreter and prover now agree on what a program means.

Overflow is not an error variant. A raise would have to appear in a
`fails` row, and putting `Overflow` in every row is the implied-variant
mistake already in the ledger. An undischarged obligation firing at run
time is the same event as `the` turning out not to be well defined, and
is reported the same way.

#### What the profiling says

`benchmarks/overflow/`, gcc -O3 -march=native, two cores, best of
repeated runs with the loops warmed:

| workload | unchecked | branchless check | branch per op |
|---|---|---|---|
| element-wise add (independent lanes) | 0.132 ns/elem | **0.135 — free** | 1.01 — 7.3x |
| 16 MiB reduction (serial accumulator) | 0.052 ns/elem | 1.078 — 20.8x | 1.642 — 31.7x |
| register-only add | 0.102 ns/op | 0.620 — 6.1x | 0.655 — 6.5x |
| register-only multiply | 0.404 ns/op | 1.047 — 2.6x | 1.780 — 4.4x |

Two findings, neither of which was predictable by reasoning:

**The branch is the enemy, not the check.** Detecting overflow into a
flag and testing it once at a boundary costs essentially nothing when
lanes are independent — 0.135 against 0.132. A branch per element costs
7.3x. So checked arithmetic must lower branchlessly: accumulate the
carry as data, test at a declared boundary. Lowering it as a trap per
operation would be the slow version of the right idea.

**A per-operation check destroys associativity, and that is the whole
reduction cost.** A reduction is fast because the compiler reassociates
it into SIMD lanes; overflow detection per operation makes the order
significant, so it cannot. `-fopt-info-vec` confirms it directly: the
unchecked reduction vectorises, both checked forms report "couldn't
vectorize loop" and "unsupported use in stmt". The element-wise
workload vectorises in all three forms, which is why it is free there
and 20-30x in a reduction.

This inverts the usual framing. The proof obligation is not a safety tax
paid for with speed: in a reduction it is the *only* way back to the
vectorised loop. Discharged, the check is gone and the compiler is free
to reassociate. Undischarged, the loop runs 20-30x slower. Verification
buys performance here rather than costing it, and the bound it forces is
one the author should have been stating anyway.

#### What implementing it found

Switching the obligation on refuted 51 obligations across the corpus
immediately. Three were soundness bugs in the generator, all of the same
shape — **an obligation was being discharged without the context it arose
under**, which asks it to hold on function entry and so refutes correct
code:

- a loop body's obligations lost the invariant and the guard;
- an `if` branch's obligations lost the branch condition;
- the `decreases` measure was built one line outside the loop's context,
  so `n + 1 - i` had to defend itself against an `i` the loop never
  reaches.

A fourth was a rule the language had never stated: **invariant conjuncts
are ordered, and each may assume the ones before it** — exactly as
`requires` clauses and a record's `where` clauses already are. Without
it, a bound and the fact it bounds cannot appear in the same invariant:
`total == i * (i + 1) / 2` is not well defined for every `i`, and its
sibling `i <= n` is what makes it so. `loop.hew` had them the wrong way
round.

A fifth was a real bug in the corpus, and the cleanest demonstration of
the whole change. `chan.hew` declared

```
fact double(n: u32) -> u32 { n * 2 }
```

A `fact` is total by construction. `n * 2` is not total over u32 — it
leaves the width at n = 2^31, which is half the domain. Three
adversarial reviews and 294 tests did not find it; the obligation found
it on the first run, with a witness. The same shape appeared in
`cidr.hew`'s `netmask`, whose `32 - p` underflows u8 for p > 32.

Neither can be fixed with `requires`: a `fact` may not carry one,
because nothing discharges a precondition in specification position. The
bound belongs in the type — `type Prefix = u8 where this <= 32` —
discharged once at construction rather than at every call. Which is
where hew wanted it all along, and which is how the hole in §16.9 came
to light.

### §7b. Refinement types: checked at construction, and only there

Found while moving an arithmetic bound into a type, which is the
idiomatic fix the no-overflow obligation pushes every author toward
(§12b). `type Prefix = u8 where this <= 32` accepted 200: no static
error, no runtime check, no obligation. The refinement was decorative.

Three independent causes, each separately wrong:

- **`unalias` resolved the declaration away.** `type Prefix = u8 where
  …` was treated as a transparent alias for `u8`, so
  `assignable(u8, Prefix)` was true and nothing ever demanded a check.
- **A scalar has no literal.** A record's `where` is checked because
  `RecordLit` creates a call-graph edge to it. A scalar had no
  construction site, so nothing checked it at a call, a `let`, an
  assignment or a return.
- **The prover treated a cast as the identity.** `if name in
  self.c.types: return args[0]` — one line, no obligation. The one place
  a refinement is claimed was the one place it could not be refuted.

Record-field refinements (`prefix: u8 where prefix <= 32`) *were*
enforced. Lifting the bound into a named scalar type — the better
design — silently removed the enforcement.

**The rule.** A refinement is checked where a value of that type is
constructed, and nowhere else. The decisive argument is consistency with
what hew already did, not a borrowing from Rust: a record's `where` is
checked at `Cidr { base: …, prefix: … }`, an explicit construction the
author wrote, and *not* on assignment, argument passing or return.
Checking scalars at every entry would make scalars the odd ones out and
would insert runtime checks at boundaries the author cannot see — the
implicit-cost shape the ledger already rejects (§14).

So:

- **Identity and representation are now separate.** `unalias` gives
  identity and stops at a declaration carrying a `where`; `underlying`
  resolves through to the representation and is what widths, solver
  sorts and arithmetic results are computed from. 23 call sites were
  classified; the single site that wants identity is the one that looks
  up a `where` to assume.
- **A refinement is one-way in assignability.** Forgetting it is
  implicit — a Prefix *is* a u8 and reads as one. Acquiring it is not.
- **Construction obligates.** `Prefix(x)` emits the `where` as a proof
  obligation, discharged statically where the solver can
  (`requires raw <= 32`, or an in-range literal, both discharge and cost
  nothing at run time), and trapping where it cannot. Record literals
  now obligate too: the generator had been *assuming* a `where` of every
  value of the type while never discharging it at the one place it could
  be false, which is fail-open at the proof level whatever the runtime
  does.

**What it costs.** A refinement propagates up the call chain until
someone constructs. `chan.hew` shows it plainly: `double` takes a
`Half`, so `pure_tail`, `forward`, `relay` and `pipeline` all do, and
the check lands at the real boundary. That is the newtype discipline's
known cost and it is the intended behaviour — the bound is stated once,
where the data arrives, instead of being repeated as a `requires` at
every call inward. `cidr.hew`'s `allocate` lost exactly such a repeated
`want <= 32`.

**What it found immediately.** `sweep` builds `Cidr { base: at,
prefix: want }` from an arbitrary `at` without establishing that `at` is
aligned to the prefix — a misaligned CIDR from an address allocator. The
obligation refutes it with a witness. Nothing had ever asked.

### §12c. Closing the unmodelled set

27 obligations could not be expressed. That is not a small defect in a
verifier whose first principle is that an unexpressible check is a
refusal: a third of what the corpus claimed was neither proved nor
disproved. Closing them took five changes, and every one was a case of
the generator having the right rule and not reaching it.

**A call in value position.** `let x = f(y)` was summarised by `f`'s
contract. A bare `f(y)` in tail position was UNMODELLED — the same call
in a different syntactic slot. Value position went through the term
language, which has no way to summarise a contract or record the
precondition a call site owes; it could only refuse. Routing value
position through the same rule closed 8.

**An effect operation in value position.** An effect operation has no
contract, so the only sound summary is a value nothing is known about: a
fresh constant, with the arguments still built because an obligation can
hide in one. Closed 6.

**Calls nested inside expressions.** `chan.recv(ch) + drain(ch, n - 1)`
has two impure operands. Both are evaluated, left to right, so naming
them changes nothing, and the hoisted form is one the existing rules
already handle. `&&`, `||` and `==>` are the exception — their right
operand is conditional, so hoisting it would evaluate it
unconditionally, a different program. Those desugar to `if` instead,
which hands the branch to the WP and carries the branch condition into
the obligations found inside it. The same hoist was then needed in
statement position: a non-final statement goes through a different path,
so `ok = store.put(…)` inside a loop body stayed unmodelled after value
position was fixed.

**`the` and `one` never needed cardinality.** They were grouped with
`count`, which does, and refused for it. `one x in xs :: P` is existence
plus uniqueness — an ordinary formula over the same membership relation
`all` and `any` already use. `the` is its elimination form: a constant
known to be in the collection and to satisfy the predicate, with
existence and uniqueness *owed* rather than assumed. Assuming them would
let a specification name a value that need not exist, which is a way of
proving anything.

This one mattered more than it looked. `dpll.hew` states the invariant
that makes `the c in trail :: c / 2 == v` well defined as
`all c in trail :: one d in trail :: d / 2 == c / 2` — a variable is
assigned at most once. With `one` unmodelled, that hypothesis could not
be expressed, so the uniqueness obligation on `the` had nothing to
discharge it and came out refuted in both solvers. Modelling `one` closed
the loop: 133 proved became 256 in a single change.

**`within`.** Whether a budget is exhausted is not something the program
decides, so neither does the prover: an unconstrained boolean, with the
postcondition required on both paths and nothing assumed about which is
taken. A proof that relies on the body finishing is not a proof, which is
the whole point of a deadline.

**A loop with no invariant** is now summarised with `true` rather than
refused. `true` is sound and proves little, but refusing reported the
whole enclosing function as unmodelled — so a loop with a measure that
does not fall was a *refusal* rather than a *refutation*, which is
weaker and hid everything else in the body. `loop.hew`'s deliberate
`broken` is now correctly refuted with a witness.

**Result.** 394 proved, 1 refuted, 10 unknown, 0 unmodelled — and
the one refutation is the example that is supposed to fail.

That first read as 284 proved and 29 refuted, and that figure was
wrong — inflated by a soundness bug in the `the` encoding, described in
§12d. It is recorded here rather than quietly corrected because it is
the second time on this project that a number improved for the wrong
reason, and because the lesson is the same both times: a verifier that
has just got much better at proving things is a verifier to be
suspicious of.

The refutations are real and carry witnesses — unbounded arithmetic in
`dpll`, the misaligned-CIDR construction of §7b — and are left standing
as findings rather than patched away. The 48 UNKNOWN are the step
budget, not falsity: they are obligations the solver did not finish
inside its resource limit. UNKNOWN is not proved, and is counted
against.

### §12d. The `the` encoding was unsound, and the numbers it produced

`the x in xs :: P` is encoded as a constant known to be a member of the
collection and to satisfy the predicate, with existence and uniqueness
owed as obligations. The fact that the constant has those properties was
asserted as an axiom — and asserted unconditionally.

The term encoder builds both arms of an `if`. So in `cdcl`:

```
if any st in t :: st.var == v {
    if (the st in t :: st.var == v).value { 1 } else { 0 }
} else {
    2
}
```

the axiom "a matching element exists and satisfies the predicate" was
asserted on the branch reached precisely because no such element exists.
That is a contradiction, and a contradiction proves everything
downstream of it.

**How it presented.** Not as a wrong answer. It presented as
`push_step`'s precondition being reported *inconsistent* — which is
exactly what a satisfiability check returns under an explosion — and
that was initially read as a bug in the corpus rather than in the
generator. The tell was that it sat next to a sudden jump in the proved
count.

**The fix.** Branch facts in the term language are now conditional on
their branch, as they already were in the weakest-precondition rules.
The `the` axiom is asserted under the path condition that reaches it.

**What it cost.** Guarding the axiom puts a quantifier on both sides of
an implication, which defeats e-matching and makes the queries far
harder. `dpll` went from 3 UNKNOWN to 40 at the default resource limit.
Raising the limit resolves most of them to REFUTED rather than PROVED —
they were false, and were being carried by the explosion — but a limit
large enough to finish the rest exhausts memory first.

**The standing lesson**, now twice: a verifier that suddenly proves much
more has usually become less sound, not more capable. Both times the
jump was visible in the numbers before the cause was understood.

### §12e. Making the proofs affordable

Two separate problems wearing the same clothes.

**The encoding was dear.** Guarding the `the` axiom by the path
condition (§12d) was sound but expensive: a path can be any formula,
quantifiers included, so the axiom became a quantified implication whose
antecedent grew with the context, and e-matching fell apart.

The fix is the Skolem form. If something in the collection satisfies the
predicate, then what `the` names is such a thing; otherwise the axiom
says nothing. That is the smallest antecedent that still blocks the
contradiction, and — the part that matters — it does not depend on where
the term appears, so the same `the` yields the same axiom everywhere.
`dpll` went from 40 UNKNOWN to 19, and most of what resolved resolved to
REFUTED: those obligations were false, and the solver could not get far
enough to say so.

**The proofs were being rediscovered.** A discharged query is an
artefact. Its SMT-LIB form is hashed, the solver is pinned and seeded,
and the digest is bit-identical across runs — so re-deriving a proof
that nothing has invalidated buys nothing but minutes, and a check that
costs minutes is a check people skip.

*(Deleted: see §14.)* `proofs.lock` records the verdict against the digest. The digest covers
every assertion — axioms, hypotheses, negated goal — so any change to
the program, its contracts or the generator changes it, and a stale
entry cannot be hit by accident. An entry from a different solver
version is ignored.

UNKNOWN is recorded too, which took some arguing with. It is not a
result, and the first version refused to record it on exactly that
ground — but the unknowns are the slow ones, so refusing left the cache
saving 20%. "This query did not finish within N steps" is as
reproducible as a proof, provided reuse requires the same N. Raise the
budget and every unknown is retried, which is when you would want it
retried. It is still not a pass and is still counted against.

Corpus, 14 files: **52 s cold, 15 s warm, identical verdicts.**

**Making the question cost more than answering it.** A question leaves out
facts about things the goal does not mention, and to know what a fact
mentions its terms were gone through, for every fact from the start. A field
written in a list of records gives a term made of the one before, so facts
share nearly all of theirs, and a long function with several such writes
took the solver a sixth of its time and this more than half. What a term
mentions is now what its parts do, worked out once. The questions are the
same to the byte; `tests/parts/prover.py` counts the terms looked at,
because the budget in solver steps cannot see this.

### §12f. What 43 refutations actually were

`dpll` carried 45 of the corpus's 59 refutations. Three edits closed 43
of them, and not one was a patch to the code — each stated something the
algorithm already maintained and nobody had written down.

**One conjunct closed 37.** The Solver's `where` bounds the trail with
`len(trail) <= nvars * 2`, and that multiplication overflows u32. Every
site that touched a Solver owed it and nothing discharged it, so one
unstated bound showed up as 37 refutations across five functions. Adding
`nvars <= 2147483647` *before* the conjunct that needs it — order
matters — closed all 37.

**A packed literal needed room for its tag.** `code` packs a literal as
`v * 2 + neg`, so the variable index has to leave the low bit free. The
packing was always there; the bound was not. `where v <= 2147483647` on
`Lit` closed three more.

**Two trusted functions promised nothing.** `first_unit` and
`first_unassigned` are host-provided — body-less, believed. Neither
declared an `ensures`, and both feed a packed index straight onto the
trail. A trusted function that says nothing is the worst kind: it cannot
be checked and it is believed anyway. Giving them the bound they always
honoured closed the rest.

`dpll`: 113 proved / 45 refuted / 19 unknown, to 177 / 2 / 0.

### §12g. A `&mut` function cannot promise what it changed

The two refutations left in `dpll` are the same one twice, and they are
a hole in the language rather than in the program.

`propagate` loops while `step` reports progress, and measures the loop
by how much of the trail is left to fill. For that measure to fall,
`step` must promise that returning `true` means the trail grew. It
cannot. There is no way to refer to the pre-state of a `&mut` parameter
in a postcondition — no `old`, no entry snapshot, nothing in the
grammar, and not one `ensures` on a `&mut` function anywhere in the
corpus.

So: **no function that mutates can promise it made progress, and
therefore no loop driven by one can be shown to terminate.** Every
`decreases` on such a loop is unprovable in principle, not merely
unproved. For a language whose termination story is a signature
obligation, that is a sizeable hole, and it was invisible while the
obligations around it were failing for ordinary arithmetic reasons.

### §12h. The corpus, clean

**385 proved, 3 refuted, 8 unknown, 0 unmodelled.** Every refutation
that can be fixed is fixed. What is left is one language hole, counted
twice, and one example that is supposed to fail.

Not one fix was a patch to an algorithm. Every single one wrote down
something the code already relied on:

| | was | now | what was missing |
|---|---|---|---|
| `cidr` | 53 / 6 | 101 / 0 | the last address is not `base + size`; alignment; containment; `last` was an unconstrained parameter |
| `dpll` | 113 / 45 | 176 / 2 | `nvars * 2` must fit u32; a packed literal needs room for its tag; two trusted functions promised nothing |
| `cdcl` | 9 / 6 | 24 / 0 | a trail assigns each variable at most once; the level cannot exceed the variable count |
| `chan` | 12 / 3 | 23 / 0 | a channel datum was an unconstrained u32, so summing two overflowed |
| `batch` | 10 / 1 | 18 / 0 | an iteration counter with no ceiling |
| `deadline` | 9 / 3 | 15 / 0 | `grind`'s precondition, never propagated to its callers |

The pattern is the same every time and it is the thesis of §12b stated
as evidence rather than argument: **the bound was always owed.** The
code was correct in practice because its callers happened to honour
something nobody had written down, and the obligation is what forced it
into the signature where a reader — or a compiler — can see it.

Two of them are the kind of bug that matters. `cidr`'s `last` was an
unconstrained `u32`: the caller passed the pool's last address, the
contract never said so, and the witness was a /28 pool with
`last = 2^31`, which lets the walk step clean out of the block it
claims to be in. `dpll`'s `first_unit` and `first_unassigned` are
host-provided, body-less and believed, declared no postcondition at
all, and fed a packed index straight onto the trail. A trusted function
that says nothing is the worst kind: it cannot be checked and it is
believed anyway.

The three remaining:

- `dpll` ×2 — one hole twice, open question 11: a `&mut` function
  cannot promise what it changed, so no loop driven by one can be shown
  to terminate. Not fixable without a language feature.
- `loop` ×1 — `broken`, whose measure is supposed not to fall.

### §12i. `old`, and four things it uncovered

A `&mut` function could not say what it changed, so none could promise
progress, so no loop driven by one could be shown to terminate (the old
open question 11). `old(e)` names what `e` was on entry. Adding it was
small; what it exposed was not.

**The postcondition was evaluated in the entry state.** Every `ensures`
was read in the environment the function started in, so any claim about
what a `&mut` parameter ended up as was either trivial or false. It now
reads the exit state, with `old` for the entry.

**A call did not change the caller's view of a `&mut` argument.** The
caller went on reasoning about the value it passed in, so a callee
could promise anything about what it changed and the caller would never
see it. A call now havocs each `&mut` argument and assumes the callee's
contract about the new value.

**`modifies` ignored `&mut` arguments.** It looked only for
assignments, so a loop invariant could assume a variable unchanged
across an iteration that changed it — unsound, and invisible while
calls did not update the caller.

**Havoc discarded what a type guarantees.** A fresh constant still has a
type, and a refined type's `where` holds of every value of it. Loops
were re-proving from nothing what the type had already established.

Each was a silent hole, and each only became visible because the one
before it was fixed.

**Where `old` is legal.** In an `ensures` and in a loop invariant, and
not in a `fact` — a fact is pure, so entry and exit are the same state
and `old` would be the identity dressed up as a claim. The invariant
case has a runtime cost the postcondition case does not: a `fn`'s
`ensures` is verified and never run, but an invariant is evaluated on
every iteration, so the entry snapshot has to be live for the whole
body. The snapshot is deep, because a `&mut` record is mutated in place
and holding the same object would make `old(x) == x` true by
construction — and it is only taken when a contract actually names the
entry state.

Allowing `old` in invariants before the interpreter could evaluate it
made the SAT solver return wrong answers rather than complain, which
the brute-force agreement tests caught. A specification construct the
runtime cannot evaluate is not a feature, it is a trap.

### §12j. The corpus proves, and the last bug was mine

**394 proved, 1 refuted, 10 unknown, 0 unmodelled.** The one refutation
is `loop.hew`'s `broken`, whose measure is supposed not to fall; the
suite now names it as expected rather than tolerating failures in
general.

The two loop measures that held out were not wrong. Writing them to
include the loop flag was correct — on an iteration that makes progress
the trail grows, on the last one it does not and the flag is the only
thing that falls. They stayed refuted because of three faults in the
generator, each uncovered by the one before:

**A call's post-value lost its type.** A `&mut` argument comes back as a
fresh constant, and nothing assumed the type's `where` of it. So the
caller knew nothing about what it got back, and a measure like
`nvars * 2 - len(trail)` could underflow in the model — which is exactly
how a loop that plainly terminates came out refuted.

**An assignment dropped the environment its own call had updated.** The
call rewrote `s`; the assignment then stored its result into the
environment from *before* the call.

**And the last statement of a block dropped it entirely.** The pure
branch threaded the updated environment; the impure branch returned
`post(None)`. For a loop body whose final statement is an assignment —
which is every loop in the corpus — the whole effect of that statement
was invisible to everything after it.

Isolating this took a twenty-line reproduction. Three hours of reading
a two-hundred-line SAT solver had produced guesses; the minimal case
produced the answer in one run. That is the lesson worth keeping.

### §12k. Two holes an experiment found in the language itself

A controlled trial — two fresh agents, same task, same repo, one with a
guide — produced a weaker answer about the guide than about hew. Both
wrote a working min-heap. Neither could state what a heap *is*.

**Indexing was banned in specification position.** The message said so
plainly: "`[]` is undefined when the index is out of range... Quantify
instead." The ban was right about partiality and wrong as a rule. The
ordering property of an array-backed structure — `cells[i / 2].v <=
cells[i].v` — is a claim about positions, and with `[]` refused there
was nowhere to write it: not a `requires`, an `ensures`, an
`invariant`, a `where`, or a `fact` body. One agent's strongest
expressible postcondition was a membership claim, true and nearly
useless.

That is §15's rule landing on hew itself: **a rule that makes something
unstateable is the wrong rule.** An author with no way to say the true
thing says a weaker thing, and the specification gets worse. Both
agents did exactly that, independently.

Indexing is allowed now, and owes `index < len(xs)` as an obligation —
partiality handled the way `the` handles it, by obligation rather than
prohibition. `xs[i]` with a bound proves; without one it is refuted with
a witness.

**Quantifiers ranged only over elements.** `all c in xs :: P` says
nothing about where `c` sits, so even with indexing allowed the heap
property still could not be written. `all i in lo .. hi :: P` is a real
bounded quantifier over the integers. Both halves were needed; neither
alone is enough.

```
type Heap = { cells: list<Cell>, n: u32 }
    where n < len(cells),
          all i in 2 .. n + 1 :: cells[i / 2].v <= cells[i].v
```

That declaration was unwritable in hew until today.

**An in-place write through an index was unmodellable.** `base_path`
walked fields and stopped at an index, so `h.cells[i].v = x` had no
nameable place and the whole enclosing function came out UNMODELLED —
which is every sift, swap and push in an array-backed structure. Both
agents' heaps "passed" with those bodies entirely unverified.

A place is now fields *and* indices, and an indexed write is modelled
with select/store: this element becomes the value, every other element
is unchanged, the length is unchanged, and the index owes `< len`. The
postcondition `b.cells[i].v == x` now proves.

**An empty collection could not be bound.** `[]` has no element type,
and the error said to write the type at the binding — naming syntax
that did not exist, which is worse than no advice. `let xs: list<T> =`
exists now, the annotation is checked so it cannot lie, and the message
is true.

The experiment is worth more than its stated result. It was meant to
measure a guide; what it actually did was put the language in front of
someone who had not already internalised its limits, and the limits
showed up immediately as things they could not say. Four holes, none of
which a review had found in three adversarial passes.

### §12l. One call rule

**The prover described in §12a to §12k has been replaced.** Those sections
stand as the record of how it was found wanting. The encoding choices in
§12a still hold; the generator does not.

The worry was that rules were being stacked rather than folded. It was
tested by writing small false programs, one for each place where two
constructs do the same thing. Twelve of them passed `check`, proved in
full, and trapped when run. All are in `tests/unsound/`. They
had three causes:

- **Something that owes a contract was not treated as a call.** A raise did
  not owe its `when`, a recursive call its measure, a `fact` its `ensures`,
  or `/` its divisor.
- **State was dropped on the way out.** What a condition wrote, what a lent
  field became, and what an interrupted `within` had already done.
- **An assumption outlived its branch.** A callee's `ensures` was asserted
  everywhere, including where the call never happens. §12d had fixed this
  for `the` alone.

Four of the twelve disagreed with the interpreter in a way that was the
interpreter's fault or a literal's: plain records were shared where §7 says
they are copied, a `let` escaped its block, and a wide literal was cut to
32 bits.

**The replacement is one rule** — owe the precondition, replace what may be
written, assume the postcondition on this path — and a signature for each
construct. The table at the head of `hewvc.py` is the whole of it. Bodies
and specifications go through one executor, so nothing can mean two things.
Assumptions live on the path; only definitions are global.

**What fell out, unasked.** `match`, error handlers and calls in a loop
guard became provable, because each is a choice between exits and exits are
now ordinary. A loop's measure is owed at the back-edge, as recursion's
always was, which deleted the flag term §12j defended as correct. It was a
workaround. `popcount` gained a definition, and `netmask`'s `ensures`,
never previously checked, was proved.

**Why believe it.** `tests/fuzz.py` runs a random program, then asks the
prover to accept that what just happened did not. Its first version found
nothing, and also found nothing when the core was broken on purpose: it was
blunt, not reassuring. `--break` undoes what the laws ask for, one thing
at a time, and the fuzzer has to catch each.

Each query runs in a solver context of its own. They used to share one, and
a verdict could change with what had been asked before it, snapshot hits
included, which made §12e's "identical verdicts" false.

It covers `&mut`, raises, handlers, `within`, `match`, loops, scoping,
copying, indexed writes, claims about every or some element of a list, and
unsigned arithmetic. It does **not** cover signed arithmetic, linear values,
effects, other quantifiers or `the`. Those rest on the suite and the corpus.

### §12m. A number is an integer

The last unknowns in the corpus were school arithmetic: that `n * 65535`
covers one more term, that the Gauss sum steps. They stalled because a u32
was *modelled* as 32 bits. §14 had rejected integers because they would
prove what the hardware does not do. That was right when overflow was
unchecked. Since §12b every operation owes that its result fits, so there is
nothing left for the bits to say: a hew integer is an integer, computed
exactly, which then has to fit.

That is said once, in the executor. It deleted a table of overflow
predicates, the sign cases and the refusal to mix signs.

**One meaning, two renderings.** No solver theory does both jobs: integers
stall on `cidr`'s masks under every encoding tried, and bits stall on sums.
So `hewnum.py` can write a number either way, and a declaration is written
in integers unless it works on bits. This is a choice of solver, not of
semantics, and is tested as one: both must raise the same obligations, and
neither may prove what the other refutes.

Each rendering has a solver context of its own. The solver knows a type by
name, so when both declared a `Cell` in one context the second replaced the
first, and what had been said of the first became a contradiction. An example
in the guide caught it.

**What it exposed.** `abs`, `min` and `max` were typed as an untyped literal
for want of a way to say "the type of the argument", so `abs(n)` on an i32
was taken for a u32. They have a type variable now.

**And one that was not about numbers.** The digest that keys the proof
snapshot was taken of a query as printed for a reader, and the printer
shortens a long formula to `...`. Two queries differing past that point
shared a digest, and a false program was given a true one's proof. The digest
is now of the solver's own text, in full. It had also been most of the
prover's running time.

### §12n. One way in

`check`, `hewprove` and `hewlock` each loaded a program for themselves, and
only the last followed `use`. There is one loader now. A line number carries
its file, so a fault in a dependency is reported there.

### §12o. The C backend

`hewc.py` emits C for one entry function and what it calls. **It compiles
only a file whose every obligation is PROVED**, so it emits no bounds,
overflow, contract or measure checks: each was settled first. The entry's
`requires` is the exception. Its arguments come from outside, so it is
checked at run time, as are the widths.

- **Lists are values, and that is where the speed goes.** Copied literally,
  rebinding a list in a loop allocates every pass and building one is
  quadratic. Storage therefore lives at function scope and is reused, a
  temporary is moved, so is a local at its last use, and
  `xs = append(xs, e)` grows in place. `Deaths` finds that use by walking
  backwards; in doubt it calls a name live, which costs a copy and never a
  value.
- **A sum is a tag and a union**, and all zeroes is an empty one. A name
  bound by `match` is a value of its own, but is read where it lies when
  neither it nor what it came from is written while it is in scope.
- **A sum that can contain itself is a pointer to a node**, one `malloc` for
  each value that carries anything. One that does not is its tag, in place
  of the pointer. Copying puts each part on a list rather than
  calling itself, so depth costs heap and never C stack. Freeing calls itself
  a hundred deep, which is quicker, and goes by the list below that.
  `-DHEW_POOL` cuts nodes from blocks and keeps the spare ones, to time what
  §10's memory might save. Printing does
  descend, and stops with an error when the stack runs out. A record that
  reaches itself through a list alone has no node to be, and is refused.
- **`let was = s.f; s.f = e` moves** what `s.f` held, if `e` does not read `s`.
- **What looks something up is asked for the part that is read.** A function
  cannot give back a borrow, so `cell_at(t, i)` copies a cell and every list in
  it. `hewpart.py` makes `cell_at(t, i).n` a call that gives only that, and
  `let c = cell_at(t, i)`, where only fields of `c` are read, a `let` for each.
  Only for a function that has no effect, writes nothing, and binds and loops
  over nothing, so how often it is asked makes no difference.
- **Memory is `malloc`'s, or with `-DHEW_ARENA` one block's**, of
  `HEW_MEMORY_MB` (all there is if not said). What is freed is kept by size and used
  again. Running out is an error and an exit status, as a deadline is: a
  compiled program is one request, and there is nobody else to tell. The
  block is reserved and not touched, where §10 wants it touched. When it is used up, neighbours
  that were freed are joined and what is too big is split, before it gives up. Input and
  lists come from it too, so the limit is on everything a program holds.
  **A loop that keeps none of what it makes has it all taken back at once** at
  the end of each pass, and frees no tree. It keeps none if nothing from outside
  the loop that holds memory is written, lent or taken in its body. It is done
  only where the body makes trees: a list keeps its room from one pass to the
  next, and that is quicker.
- **Every back-edge still polls** (law 12): one relaxed load, set by a timer
  from `HEW_DEADLINE_MS`. An interruption ends the process, because nothing
  the backend accepts could catch it.
- **A recursive function checks its stack on the way in**, against what it
  and everything it calls before the next check could use, worked out from
  the sizes of their variables with room to spare. Out of stack is an error
  and an exit status, never a fault. Finding the limit needs glibc's
  `pthread_getattr_np`, so programs that recurse or hold trees are Linux
  only.
- **C converts silently where hew computes on integers.** Mixed signs are
  done in a type that holds both, operands are pinned when a later one may
  write, and a narrowing the checker let through is refused.

`benchmarks/sudoku/sudoku.hew` is the first real program through it: a
watched-literal CDCL solver. Every index, overflow and measure is proved.
Four facts are not, and are tested at run time: a clause id is in range, a
row a call did not touch kept its length, the trail has room, and a jump
goes backwards. **Nor is it proved that an answer satisfies the clauses, or
that CDCL terminates**; it stops after a step budget.

`benchmarks/binarytrees/binarytrees.hew` is the first with a type that
contains itself. Proved: no count overflows, no list fills, every recursion
ends. **Not proved: that a tree of depth d has 2^(d + 1) - 1 nodes.** That is
a claim about every subtree, and a `fact` cannot recurse. Its output is
compared with a published entry's. A measure being an integer has a cost
too: the walk carries a bound that C's does not.

Law 6 now has a third party. `tests/fuzzc.py` runs generated programs both
ways under the address and undefined-behaviour sanitisers, and `--break`
shows it can find a backend broken on purpose. It bypasses the proof gate,
which is sound only because a run the interpreter completes has met every
obligation on that input.

### §12p. What is known of a list

**An element is a value of its type, under a quantifier too.** It was known
only outside one, so a u32 could be -1 in a witness, and a specification had
to say `0 <= xs[i].v`. The reason to withhold it was law 5: said globally,
"every element of `c` fits" is false of a list built on a branch not taken,
and a false global fact proves everything. It is not said globally. Reading
`xs[i]` teaches the path it is read on, as a read anywhere does, and a
quantifier hands back what its body learned as `all i in range :: learned`,
on the enclosing path. Every value in a list got there through a
construction, which owed that it fits. `tests/unsound/element_bounds.hew` is
the program the global version proves.

**`append` says where things are.** It promised a length and a membership,
so nothing was known of any position in a list that had grown, and a list
whose order mattered was built in two loops: grow it, then write it by
index. It promises now that the new element is at `len(xs)` and that every
position before it is as it was. This one IS global, because it is a
definition. A list, to the solver, is a length, a map from positions and a
membership, with nothing relating them but what is said; `append` defines
each of the three for its result from its arguments', so there is always
such a list and it can contradict nothing. The equation about the last place
is conditional on there being room, as the one about the length was.

The solver chooses its own triggers for it. A hand-picked one was cheaper
but is refused when the list is an `if`, and those obligations came back
UNMODELLED.

**`one` counts items, and membership counts values.** `[5, 5]` has one value that
is 5 and two items, so `one c in xs :: c.v == 5` proved, and trapped when it ran.
`one` and `the` over a list ask besides that no two positions match, and are told
that what is at a position is a member. That is all a definition may say of it:
that it fits its type is false of a list on a branch not taken, as above. Found by
reading, as the fuzzer had never been made to ask. It does now.
`tests/unsound/one_of_two.hew`.

### §12q. A hash nobody may look into

`scatter(seed, key, mask)` is a builtin because a hash table's proof needs one
thing no program could say: that this is some function, and which one does not
matter. A `fact` is unfolded wherever it is used, so with its arithmetic in view,
two rounds of 64-bit multiplying under a quantifier, the table did not prove in
eight minutes. A `fn` is opaque, but a specification may not call one, and "each
entry is in the row its key hashes to" is a specification.

To the solver it is an uninterpreted function of the three, and the lesser of
that and the mask. Nothing is assumed: the bound is in the term and not an axiom.
What is trusted is that the two places that work it out, `hewrun.py` and the C,
are functions, stay within the mask, and agree. The suite compares them and so
does `fuzzc.py`. `tests/unsound/hash_known.hew` leans on which row it gives.

Its first user is `core/hashed.hew`, which `map` runs (§12r).

**An `if` that changed a list is taken a side at a time.** So was one that
changed a record, and nobody had said lists. What two arms leave behind is
`if c { this } else { that }`, and under an `all` that was a question at each
place it was read. A claim about every item of a list then ran out of steps
though either side alone was nothing: `grow`, in `core/ordered.hew`, took two
million and failed, and takes twenty-eight thousand. The way round it was a
`while` that went round once, known by its invariant and so never joined to
anything. Both maps were written like that, and no longer are.

Each side still has to prove, so it can only be slow and not wrong. Over 108
files of the corpus, 78,025 obligations, no verdict changed and the steps fell by
one in a hundred.

### §12r. Two maps

`map<K, V>` is an unordered hash and `ordered<K, V>` an ordered tree. Nothing
hides which: they differ several times over in speed and in what they can
answer, so the author says. `docs/MAP.md` has the figures behind that.

**They are built in, and add no proof rule** (law 3). Each operation is a call
that owes and promises what GUIDE §6 says. To the solver a map is which keys it
holds and what is at each, both its own arrays, how many, and for `keys` a list.
A library would have been proved as well, but its *callers* would have carried
its rows and links through every contract: 60 to 80 times the steps.

**What they run is hew, and proved**: `core/hashed.hew`, `core/ordered.hew`. The
backend takes a copy for each K and V, with V's own type for the value. A key
goes in as a `u32`, or a `u64` where that is too narrow, and a signed one with
its top bit turned over, which keeps the order; a record goes in as it is. All
integers were `u64` at first, which cost an `ordered` of `u32`s twice the memory
and, at 3,000,000 keys, a quarter of its speed. The rows grow, and the hash is changed for a strong seeded one when a
row passes sixteen, so nobody can choose keys that make a map slow. No program
can see which hash it has: `keys` goes by slots.

**A key can be a record of integers**, because nothing in `core/` looks inside
one: a key is compared, copied and, for a `map`, given to `scatter`, which takes
either sort. The suite proves both files again with a record there. `scatter` puts the seed into every field's step. Joining the
fields first and seeding what came out would let two keys that met there meet
under any seed.

For an `ordered` that wanted an order, which is the language's and not the map's:
`<` on two records of integers goes by the first field that differs, as declared.
`ordered` first shipped refusing records on the ground that they had no order.
The ground was the gap.

**`has` and then `m[k]` look once.** The second looks first where the first found
it. The key is there if that place is in use and has that key, which is all
that looking would have said. So it is asked again rather than remembered to be
still true, and nothing need be known of what was done in between. A place
shared by every lookup in the program was tried first, and was slower than
looking twice.

Trusted, and tested by both fuzzers and not proved:

- That the solver's contract says what the one in `core/` does.
- That the proof with a `u32` for the value holds for any other, and that with
  the one record tried for the key for any other record. The code never looks
  inside either. With a `u64` and with a `u32` for the key, the suite proves it.
- That there are fewer blocks than a `u32` counts, and that a count above none
  means a first block with something in it. Both are sums over blocks. The
  compiled code asks, and stops if not.

A deadline is not polled inside `keep`, `forget` or a lookup, whose rows say
nothing of one; `keys` polls. One `keep` can file everything again, so a map of
a hundred million has that long to wait.

The first cut of `keys` let a position below zero hold a key. No map is like
that, so it was a contradiction, and everything proved: `tests/unsound/map_keys.hew`.
A second went out with the types. `lowest` and its like said everywhere that the
key fits its type, and a key made on a branch not taken need not: law 5, as for
an element of a list (§12p). It is said now where the key is asked for.
`tests/unsound/lowest_bounds.hew`, and `fuzz.py --break` undoes the mend.

### §12s. Floats, of which nothing is proved

`f32` and `f64` are IEEE 754 binary32 and binary64, to nearest, ties to even.
They came for the port of DOOM 3, whose reference works in them (§14).

**A wrong float may put a monster in the wrong place. It may not read outside a
list, or keep a loop going.** So each operation is a call with no `ensures`:
its answer is any value of its type. That needed no proof rule. An `if` on a
float comparison is an `if` on an unknown `bool`, so both ways are proved. Two
askings of one question need not agree, as far as a proof knows.

`==` is where this could have gone wrong. Everywhere else in the prover `a == b`
is the solver's equality, under which `x == x` is true. For a NaN it is false,
and what is false and assumed proves everything. So a float's comparisons never
reach the solver, and two records or lists that hold a float are not compared at
all. `tests/unsound/nan_*.hew` are what would prove, and `tests/fuzz.py --break`
puts floats in order on purpose and is caught.

**A specification cannot read one**, nor a `where`, a `fact`, an invariant or a
measure. It may speak of what holds one: a length, or the integers beside it. A
claim about a float could be stated and never proved, and that is what an author
must not be offered. It costs one thing worth having: a function cannot promise
that a record with floats in it is unchanged, only that its other fields are.

**The bits are the same wherever it runs.** Each operation is rounded once, to its
own width:

- The compiler says `-ffp-contract=off`. GNU C otherwise joins a product and a
  sum in one rounding wherever the processor has the instruction, and
  `-march=native` gives it one. `-ffast-math` is never said.
- The interpreter has only binary64, and rounds each f32 operation again. For
  `+ - * /` and `sqrt` that is the same as rounding once. It is not for a decimal
  or an integer, so those are rounded from the exact value.
- Every NaN is one NaN. What bits a sum of two gives differs by processor, so
  `to_bits` gives one pattern for any.
- To an integer is total: towards zero, held to the ends of the range, 0 for a NaN.

`python3 tests/floats.py 10` works out ten million, half of them on numbers that
go wrong, by the interpreter, by compiled hew and by C written by hand. The suite
does fewer, and shows that C built to hurry is caught.

There is no implicit conversion, though an integer has one. `f64(x)` loses nothing,
and it is written all the same, because which width a sum is done in changes the
answer.

**The elementary functions are hew's own** (`std/float.hew`), so that no C library
is among the things an answer depends on. They are made of the operations above
and nothing else, and are proved total. The f32 ones work in f64 and round once,
to 0.51 ulp or better. The f64 ones are within 1 ulp for `sin`, `cos`, `exp`,
`log` and `atan`, and 2 for the rest. An angle of any size is reduced exactly
(Payne and Hanek's method, in integers). `fmod` is exact, special cases are C99
Annex F's, and every NaN that comes out is one NaN.

What has been shown and how is not the same for the two widths. `python3
tests/elementary.py --all` puts all 2^32 arguments of every f32 function of one
argument through the compiled code, against glibc's `long double` and libquadmath,
and reports the worst. The rest is sampled: `python3 tests/elementary.py 100`
draws a hundred million arguments and reports the worst by function, so for the
f64s and the f32s of two arguments the figures are bounds found and not bounds
proved. The suite holds the bits of a table of hard cases still, and compares the
interpreter with the compiled program.

### §12t. What the host has, only the host may say

`std/screen` keeps what the card was sent in the fields of a `Screen`, and `draw`
owes that it stays inside them. A program could write `s.corners = 99`, and then
owed nothing: the contract was sound and what it spoke of was not. Law 4, as
nobody owed that the field was so.

So a linear type that some function with no body returns is the host's. A
function with a body may read one, hold it, lend it whole and give it back, and
may not make one, write a field of it at any depth, or lend part of it by `&mut`.
A type whose maker has a body is unchanged. Nothing in the corpus had done this.

`std/canvas` is built on it, for a game in colour: what the card was sent is a
list in the `Canvas`, which only the host writes, and every draw owes that it
stays inside it. Indices are checked against their mesh once, when they are sent,
and not at each draw. Implemented: `python3 tests/canvased.py` draws with each of
it and reads the pixels back, with the C under the address and undefined
behaviour sanitisers, and shows that a caller which leaves out any one
`requires` is refused. The C (`std/canvas.c`) is trusted, and the shaders a
program gives it are not verified. `tests/canvased.py bench` times a frame.

A shader may read how far away each pixel is, from a `Distance` that `grab` filled:
a copy, so that what is drawn meanwhile is hidden as before and no draw reads what
it is drawing into. It is not sent bytes, as nothing needed it.

## 13. Evidence

**Z3 rigs** (`rigs/`). Run under a deterministic harness. Discount them: the
same author wrote and marked every model, and revised models that disagreed
with predictions. Several results are known theory with step counts attached.

| rig | question | result |
|---|---|---|
| 1, 1b, 1c | do space bounds compose? | yes, but the feature was later dropped; found the recursive-function stall |
| 2 | handlers and linearity | zero resumptions leak obligations |
| 3, 3b | allocator exhaustion | bitvectors beat intervals 29:1 at scale; exhaustion needs one hand lemma |
| 4, 4b | deadlock | levels + duality suffice |
| 5 | deadlines | must be a protocol branch |
| 6 | level inference | not local; use signature variables |
| 7, 8 | variance | one law; channel level is a variance dimension |
| 9 | vacuity | four cheap checks close it |
| 10 | refutes, seam, plumbing | all three fixed; ambient authority refuted |

**The identity codebase** (`tools/rbac_routes.py`). A receiver-aware call-graph
analysis of `uni-identity` 1.20.0-rc1 (779 hand-written functions). Fifteen
functions reach `rbac.AllowRole` via seven entry routes, every one behind an
organization-scope check — the doc comment enumerating them is **correct**. A
plausible injected route guarded only by project scope is caught by nothing in
that repository: not its tests, not its Lean model (which has no notion of call
sites). In hew `check` refutes it (`examples/identity.hew`). One boundary
remains outside any compiler: ACL construction reads Group and Role custom
resources straight from Kubernetes, so authority is conferred by a resource
existing. That is a genuine `assume`.

**The SAT solver** (`benchmarks/sat/`). Same language (Go), same decision
heuristic, same instances, 400/400 answer agreement. Only the data structures
differ — observer graph versus trail with watched literals.

| variables | trail | observer graph | ratio |
|---|---|---|---|
| 40 | 135 µs | 1.48 ms | 11× |
| 80 | 455 µs | 195 ms | 429× |
| 100 | 920 µs | 985 ms | 1,070× |
| 120 | 71 ms | > 60 s | — |

The gap grows with size: worse asymptotics, not a constant factor. **This is
not hew versus Go.** Both are Go. hew's claim is narrower: ownership forbids
the slow architecture rather than merely permitting the fast one.

**Micro-benchmarks** (`benchmarks/micro/`) — the same effect three times, a
runtime question answered at compile time:

| operation | now | with the design | ratio |
|---|---|---|---|
| ACL from context, depth 20 | 83.6 ns | 1.5 ns (parameter) | 57× |
| permission check | 79.7 ns, 31 B | 1.3 ns, 0 B (bitset) | 60× |
| decode a grant | 2,121 ns, 9 allocs | 1.1 ns, 0 allocs | ~1,900× |

The decode figure compares `encoding/json` against a pointer cast; against a
generated marshaller expect ~10×. It measures parsing versus not parsing.

**The fork benchmark** (`benchmarks/fork/`). Fork cost is O(address space).
See §10 for the table and what it rules out.

**Preemption** (`examples/preempt.hew`). A compute-bound loop with an empty
effect row — no I/O, no allocation, no channel operation, nothing a
conventional runtime could use as a yield point — interrupted at a 20 ms
deadline, at a safepoint the compiler emits anyway. A function with a genuinely
empty row reaches no safepoint and needs none.

**The interpreter found twenty-two design errors** that reasoning did not:

1. `.` as quantifier separator is ambiguous with field access → `::`.
2. Call-site effect obligations need no solver. *(Since reversed: §8.)*
3. A `when` cannot mention `result`.
4. Without `&mut` the trail-shaped solver is quadratic.
5. Specifications must observe, never consume.
6. Linearity must be opt-in.
7. `else` is two constructs: recovery and boundary translation.
8. Record literals are ambiguous in condition position.
9. `decreases` is owed only on continuing iterations.
10. Dynamic contract cost is dominated by invariants — two invariants over 100
    iterations is 202 evaluations — which argues for static discharge.
11. Deadline enforcement rides on the `decreases` safepoint, so preemption
    needs no signal machinery. Found by attaching it and watching it work.
12. The first attempt at (11) was rejected by the error-row checker —
    `raised Expired, not in its fails row` — which produced the rule that a
    loop implies `clock.deadline`, and therefore that an empty effect row
    means a function cannot loop.
13. Banning `/` and `%` in specifications makes `n * (n + 1) / 2`
    unstateable. Found by `loop.hew` failing the moment the rule landed; the
    author's only escape would have been a weaker postcondition.
14. Every existing example called a `fn` from specification position — seven
    errors in `cidr.hew` alone. The hole was not an edge case, it was how the
    corpus was written.
15. `assigned` was called in `cdcl.hew` and declared nowhere. No check ever
    ranged over the body that called it. Found by writing the `fact` rules.
16. A declaration sharing a builtin's name is silently never called, because
    `BUILTINS` is consulted first. Found while naming a fact; now an error.
17. A measure must be bounded below, and `end - at` is not: `sweep` goes
    negative on its last step. Found by the measure check firing, not by
    reading the code. The honest form is `max(end - at, 0)`.
18. Making recursion declare `clock.deadline` propagates up through effect
    containment: `allocate` had to declare it too. Interruptibility is
    transitive, and the row already knew how to say so.
20. A fact's body was region kind `body`, so the rebuilt specification
    checks skipped it — the fail-open shape reappearing inside the fix for
    it, found within the hour by running the suite.
21. Quantifier variables, `match` binds and `let` names are binders; the
    first scope check reported every one of them as out of scope. A scope
    rule needs the binders enumerated as carefully as the scopes.
22. Adding the runtime's discharge edge gave every discharge function a
    self-loop, so each one reported itself as recursive. The terminal
    consumer of a value is not another owner of it.
19. Removing implied variants left `else { Expired => ... }` silently
    *accepted* and permanently dead. The removal had to come with a check
    on the other direction — a handler arm the callee cannot trigger —
    or it would have invited the very mistake it was fixing.

### Adversarial review of §10–§11

An independent reviewer was given the document and the source and told to
attack the two newest sections. It produced eleven findings and reproduced
three of them as running exploits, which were then reproduced here.

**Verified against running code, all three confirmed:**

1. **Effects execute in specification position.** `Checker.check_fn` walks
   only `fn.body`. A `requires` clause calling an effectful function performs
   the effect from a signature declaring `uses { }`. This falsifies the one
   sentence §3 uses to justify the checked/trusted split. **Closed** by
   `fact` (§12); both exploits are static errors and `examples/fact.hew` is
   the regression.
2. **Recursion is unbounded with an empty row.** `has_loop` is a per-function
   syntactic search for `While`; `decreases` attaches to a loop, and no
   signature carries a termination claim. Mutual recursion with empty rows ran
   6 ms past a 200 ms deadline with zero safepoints, then died by host stack
   overflow. The denial-of-service property claimed for an empty row is false
   as written. **Closed** by signature-level `decreases` (§12); the same
   exploit now reaches 1,290 safepoints and is interrupted.
   `examples/recurse.hew` is the regression.
3. **`Expired` escapes a written `fails { }`.** `EFFECT_VARIANTS` unions it
   into the row implicitly, so the written row is not the row, and
   `check_try` never consults implied variants at propagation sites either.
   **Closed** by deleting the concept (§9): interruption is not an error
   variant, so there is nothing to imply.

### Adversarial review 2 — full record in `docs/history/review-02.md`

Two reviewers, separate remits, neither seeing the other's work. **Eleven
findings, every one re-verified against the shipped bundle before being
accepted, every one reporting zero static errors.** Both reviewers named
the same root cause independently, and it was the previous root cause one
level out: the checks ranged over graphs built from `fn.body` while
execution reached further. They are all closed by the rebuild in §12 —
nine as static errors, two at run time (linearity is dynamic by design,
and stack depth is a runtime resource).

The three worst were all *the fix being the hole*: a `fact` cycle through
`ensures`, reproducing review 1's finding 2 inside the construct
introduced to close it; a discharge that can be interrupted re-entering
itself 49,994 frames deep with the resource still held; and ownership
built from the parameter list, so every function that acquires a resource
leaked it.

One finding was mine to be embarrassed by: §12 measured a 9.5 s quantifier
and presented it as evidence the safepoint works, without noticing the
function containing it declared an empty row. The measurement refuted §11
and was printed as support for it.

**Second round of review 1: the reviewer was given the proposed remedy and told to
attack it, not to re-find holes.** The remedy was deliberately keyword-free
— require the *callee's* declared effect row to be empty in specification
position, and make termination a signature obligation. The reviewer killed
it in two moves, both reproduced here against running code: an effect
operation is not a callee and has no row (A1), and `&mut` mutation reaches a
precondition through ownership, which is not in the row at all (A2). The
second proposal, `fact`, survived, and the reviewer's eight-item list is
what §12 implements — with three items changed after testing them:

- it said ban `Assign` and *delete* the `&mut` bullet as subsumed. Both are
  kept: one is soundness, one stops a signature claiming what the body
  cannot do;
- it said "structural recursion only". Replaced by an acyclic fact call
  graph, which is exactly checkable and one rule fewer, because nothing in
  hew can take a list apart yet;
- it said drop `/` and `%`. Kept where the divisor is a non-zero literal,
  because the blanket ban broke `loop.hew` within minutes of landing.

**Fixed:** a linear value live when a deadline fires was silently dropped —
the mechanism added to close the cooperative-cancellation complaint reopened
the leak complaint, at every loop back-edge. Now discharged (§7), with tests.

**One claim successfully defended, by measurement.** The reviewer measured the
safepoint at 57× the loop it guards and called Go's `SIGURG` cheaper. That was
an artifact of implementing the check as `clock_gettime`. No runtime reads the
clock at a safepoint; Go checks a word another thread writes:

| per back-edge | ns/iter | vs bare |
|---|---|---|
| bare loop | 0.55 | 1.0× |
| + `decreases` measure | 0.76 | 1.4× |
| + deadline via `clock_gettime` | 38.66 | 70.3× |
| + deadline via relaxed flag load | 0.50 | 0.9× |

The reviewer reproduced this, looked for a vectorisation barrier, found the
loop still vectorised and the flag still armed correctly, and withdrew the
magnitude — then turned it into a better attack on the same sentence. If a
flag load is free with or without a measure, **`decreases` was never what put
the safepoint there.** Any compiler can emit a poll on a back-edge; Go, the
JVM and .NET all do. What hew actually has over Go is narrower and still real:
Go's poll sites are function prologues, so a loop containing no calls has
none, which is the entire reason for `SIGURG`; hew's grammar guarantees a
back-edge is somewhere the compiler can always find. §14's entry is corrected
accordingly — "no signals required" survives, "unnecessary" does not, because
the flag needs a timer thread and that is an asynchronous preemption source.

**The root cause, which is better than the one proposed here.** The five holes
are one hole: **every check ranges over `fn.body`, while an increasing share
of the program executes in signature position.** Specifications are an
executable second language with arbitrary calls, unbounded time and arbitrary
effects. And the thesis manufactures it — the more meaning is moved into
signatures, the more of the program runs where the checker is not looking.
Principle 3 is a constraint on the programmer that the implementation read as
a licence for the checker.

The prescribed fix, not yet applied: give the specification language its own
effect row fixed at `uses { }` and its own totality obligation, as Dafny's
`function`/`method` split, F*'s `Tot` and ACSL's logic functions all do. Add a
termination obligation at signature level rather than loop level. Both are
one rule each and both are cheaper than the five patches they replace.

## 17. Modules, the lockfile, and the variance law

A language without a way to collaborate is a toy, and one that lets a
collaborator break you silently is worse than a toy.

**A module is a file. `use other { a, b as c }` names what you depend
on.** Explicit, with local renaming, and the first draft of this section
got it wrong: it said a collision was simply an error, which states the
restriction without the mechanism that makes a restriction liveable.
"Rename locally" is meaningless if the only place to rename is the
dependency's own source, because then you have forked it and the
lockfile protects something nobody else has. Three reasons for the form
it has now:

1. **A wildcard import makes *adding* a declaration a breaking change.**
   Import everything from `quota`, and the day `quota` grows a name you
   already use, their addition breaks you. The variance law one section
   above exists to say additions are safe, so a wildcard import
   contradicts it. Tested: a dependency gaining a name the consumer
   already declares changes nothing.
2. **Only the importer can resolve a collision without forking.** Two
   independent libraries exporting `fits` is nobody's mistake. The
   consumer writes `use alpha { fits as fits_budget }` and uses both.
3. **The lockfile can then record what you actually depend on**, so a
   revision's blast radius is computable rather than "every module that
   said `use`".

**A name is a local view.** Each module resolves its own names through
its own map — its declarations plus its imports under whatever local
names it chose. The canonical name is the bare name when one module
declares it and `module$name` when two do, so clashing dependencies are
both usable and the common case stays readable. The root module keeps
its names as written, because its errors are the ones a person reads.

This matters more for hew than for most languages, and for a reason the
first draft missed: the keystone decision was **no abstraction over
functions**, so each combinator is written out per row it accepts.
Monomorphism means more names, so collision pressure here is higher than
elsewhere, not lower.

**The lockfile records the promise, not just a hash.** `hew.lock` holds
each declaration's canonical signature text alongside its digest. The
digest tells you something changed; the recorded signature tells the
checker whether the change was *allowed*, without needing the old source
tree. It is also auditable — a human can read the lock and see what was
committed to, which a tree of hashes does not give you.

**The variance law, enforced.** A revised signature may only permit a
subset of what the previous one permitted:

| clause | may only | how it is checked |
|---|---|---|
| `requires` | weaken | **the solver**: old ⇒ new |
| `ensures` | strengthen | **the solver**: new ⇒ old |
| `uses`, `fails` | shrink | set containment |
| parameter and return types | stay | equality |
| category | move toward `fact` | never back: a specification may call a fact and never a fn |
| a body | appear, never vanish | the trusted set only shrinks (§3) |
| `linear` | be dropped, never added | callers do not consume what used to be plain |
| a measure | change only inside a singleton component | rig 11; the lock records SCC membership |
| a type's `where` | not change | strengthening breaks every constructor, weakening breaks every consumer |

**Preconditions and postconditions are why this came after the solver
and not before.** Without one, the law could only ever have been string
equality — any rewording would read as breaking, and a genuine
weakening would read as fine. With one, the checker gives a *witness*:
strengthening `reserve`'s precondition from `fits(q, want)` to
`fits(q, want) && want > 0` is refused with `want = 0`, the exact caller
it breaks.

**The case it exists for is the change that compiles.** Most breakage is
caught by the ordinary checks the moment a dependant is rebuilt — a
grown effect row, a new error variant. The ones that matter here are the
revisions that pass every static rule in their own module and break
consumers the author cannot see: a strengthened precondition, a weakened
postcondition, a `fact` that became a `fn`. `examples/mod/` is the
worked pair.

    hewlock.py commit FILE    record what this release promises
    hewlock.py check  FILE    is the revision allowed?

`check` exits non-zero on any breaking finding. A revision that permits
more is a new name, not a revision.

## 14. Ledger of rejected ideas

Kept so the same ground is not retaken.

| rejected | why | replaced by |
|---|---|---|
| Matching an effect's precondition as text, without a solver | A second implementation of the call rule that refused true programs | The call rule, and `check` runs the prover (§8) |
| A term builder and a precondition generator, side by side | Each construct was described twice, and the two drifted. Every fix in §12b to §12k was to one of the copies | One executor and one call rule (§12l) |
| Assuming a callee's `ensures` as a global axiom | It holds only where the call happened. Elsewhere it can contradict, and a contradiction proves everything | Assumptions live on the path |
| A loop flag inside its own measure | A workaround for owing the measure on a pass that ends the loop | The measure is owed at the back-edge |
| A fuzzer that asks whether a proved claim ever fails | Missed six of seven deliberate breakages: random claims are too rarely both provable and false | Offer the prover a known falsehood (`tests/fuzz.py`) |
| Mandatory static space bounds | Unstateable for real code: peak depends on state, not request size; amortised structures force worst-case bounds | Failable allocation against a charged arena |
| Admission control before work starts | Fell with static bounds — **partly reversed**: it needs a *current* measure (in-flight count, arena occupancy, observed lateness), not a static per-request bound | Runtime-measured admission, paired with EDF |
| Handlers resume *exactly* once | The multi-shot half only protected static bounds | At least once |
| Whole-program level inference | Invalidates cached proofs on unrelated changes | Level variables in signatures |
| `assume` for sibling-function preconditions | They are contracts about compiled code | An effect carrying `requires` |
| Separate `on <Variant>:` clause | Same predicate in two places | `when` on the variant |
| Defaults for every omitted clause | Optimised for a human author; hid empty error rows | Rows mandatory, other clauses when meaningful |
| Every clause written always | Overcorrection: `requires true` claims nothing | As above |
| `.` as quantifier separator | Ambiguous with field access | `::` |
| `blocks below L`, inline `where` on params, `no x . P`, `@` sigil | Second spellings | Deleted |
| Every record moves | A `Lit` is not a socket | `linear type` opt-in |
| `requires P` alongside `fails { X when !P }` | The variant is unreachable | One or the other |
| Mid-body `return` | Second spelling of the tail expression | Deleted; forced the recovery/boundary split |
| Novel syntax as a feature | Model fluency comes from a corpus hew lacks | Rust-shaped bodies |
| Transliterating cached state and policing it | Idiomatic hew has no such state to desync | Derived state stays derived |
| A guaranteed share of memory for each request | Memory that nobody else may use. It served fewer at every load that mattered, and all depended on its size | One pool, where whoever asks for too much ends |
| Ending the largest request, or the newest, or having the one that asks wait | The largest gained 4 points in a hundred at most, the newest was worse, and those who wait hold what the others wait for | Whoever asks ends |
| Per-request `fork` | Cost is O(address space): 2.8 ms at 128 MB RSS, against 0.34 µs for an arena reset. A service gets slower to fork as it grows | Coroutines in-process; fork only at trust boundaries |
| Signal-based async preemption (Go's `SIGURG`) | **Corrected.** Not unnecessary — the flag scheme needs a timer thread, which is an asynchronous preemption source. What is avoided is the signal handler, because the grammar guarantees findable back-edges where Go has only function prologues | A relaxed flag load on the back-edge, 0.9× |
| `defer` for resource cleanup | Must be remembered at each site — the class of mistake the language exists to delete | `discharged_by` on the type: linearity already implies exactly one consumer |
| Reading the clock at a safepoint | 70× the loop it guards | A relaxed load of a flag written by a timer thread |
| `async`/`await` keywords | The effect row already says which functions can suspend; a second colour is a second spelling | Lowering driven by the row |
| A `within` that writes what its caller has, compiled | Cut off part way, a value is in pieces, and putting it back means a copy of all it might write | One call, that returns what it made |
| `with db { .. }`, to keep what is held for several questions | A function that is lent it does that, has a contract, and cannot be cut off by its asker's deadline | Write the function |
| A thread for each held thing, or finishing its call by the asker's deadline | Waking one costs more than most calls. Late askers would leave it half done, or have it begun again each time | The asker runs the call, with the held memory and time |
| HTTP in the runtime | A large piece of C that nobody proves, facing the internet | Bytes, and a library in hew |
| An entry point with a hook for warm-up | It is what a function does before its last line | `serve` is a statement |
| Unbounded channels | Converts overload into latency that every client times out on anyway | Bounded, depth in the type |
| FIFO scheduling | Deadlines are in the type system and descend with the call; ignoring them wastes information already present | Earliest-deadline-first plus admission control |
| A linter, or any warning tier | Go's answer to a permissive language is an ecosystem of linters telling you how to use it — `errcheck` for the errors it let you drop, `lostcancel` for the `defer cancel()` it let you forget. gofmt is the counter-example and the proof: the one convention Go made non-negotiable and first-party is the one nobody argues about. A warning is ignored by a human and suppressed by a machine, so it never had teeth | Principle 7. Checkable conventions are compile-time rules; the rest are advice and are deleted |
| Hand-written lists of the places a check must visit | Two reviews, sixteen holes, one shape: a place nobody listed was never visited, and a construct nobody named was allowed. The list is always shorter than the language | `regions()` and `graph()`, derived from the declarations, with an assertion that fails the build when a clause it cannot classify appears |
| A deny-list for specification position | `Index` was partial and unlisted, so it passed — and so would anything added to the grammar later | An allow-list: refused until someone decides it is total and pure |
| Totality asserted in a comment | `min` and `max` sat in a set whose comment said "each is total". They are not, over a list | The table records the arity that IS total, and the checker reads the table |
| `?` as the propagation marker | The interpreter propagated regardless; `?` was a static marker on the calls the author chose to mark, and the unmarked ones were never row-checked | Every call is row-checked. `?` deleted |
| In-place list mutation | A list reachable from a refined record could be mutated behind its `where` with no re-check possible. Policing it needs a borrow checker that does not exist | A list is a value. The mutators and `[]`-assignment are deleted; `append` returns a new list |
| Ownership by parameter list | Every function that ACQUIRES a resource was outside both the must-consume check and the discharge | Ownership follows the value: a linear value a frame creates is owned by it |
| Bounding recursion by the measure alone | The measure bounds its own value, not the frame count. A correct recursion killed the process | A depth bound derived from the host's limit; exhausting it is a rejection |
| `decreases` mandated in prose, optional in the parser | A convergence loop with no bound was accepted while the document claimed every loop had a measure. A loop and a recursive call are the same back-edge | Required on every `while`, by the rule that already required it on recursion |
| Forbidding a discharge from failing or looping | Both rules existed because a discharge inherited an expired deadline. They made checkpoint-on-interrupt unwritable, which is the batch case | A grace budget for the unwind, a once-only guard, and failures recorded rather than propagated |
| IEEE 754 floats, **reversed 27 December 2026, below** | Hostile to verification, not merely awkward: addition is not associative, so neither compiler nor prover may reorder; NaN breaks trichotomy, so `x <= y \|\| y <= x` is false and ordinary refinements stop holding; `-0.0 == 0.0` while `1/-0.0 != 1/0.0`; and Z3's FPA theory is far slower than bitvectors and linear arithmetic. §2's standing constraint — obligations stay inside what a solver does well — already excluded them. Simon's read from 25 years: money in minor units, time in nanoseconds, addresses as integers, and the exception is graphics | Integer arithmetic. If numerics are ever wanted, fixed-point as a **library type with the scale in the type** — which is what the refinement system is for — not IEEE 754 in the language |
| Fixed point in place of floats, as the row above said | Graphics was named there as the exception, and it came. The port of DOOM 3 is checked against dhewm3 tick for tick, and dhewm3 works in floats. A fixed-point number can be as good, and can never be compared with one exactly: a difference would be a fault or a rounding, and nobody could say which. What the row says of proofs still stands, so a proof is told nothing | `f32` and `f64`, of which a proof knows only that they are values of their type (§12s) |
| A float literal that takes the width of what is beside it, as an integer's does | An integer means the same at any width. `0.1` does not, and C++ works `x * 0.1` out in an f64 where `x * 0.1f` is an f32, so the width a sum was done in has to be in the source | `0.1f` is an f32 and `0.1` an f64, and the two do not mix |
| Solver's equality for a float's `==`, or a theory of floats | With a NaN about, `x == x` is false, and the solver's never is: everything after it would prove. The solver's own theory of floats is sound and slow, and nobody has asked for a proof about one | Every operation gives any value of its type |
| Parameter types parsed and ignored | Everything was checked syntactically over names, which blocked the static half of a specification, VC generation, and forced two review compromises because a target's type was unknowable | A type checker (§6a), fail-closed: no `any`, no holes, element types written |
| A bare `list` or `set` | An unwritten element type is a hole, and a hole is what a type checker exists to refuse | `list<T>`, `set<T>`, `tuple<A, B>` |
| Undeclared host functions | The DPLL example called two names declared nowhere. The threat model says the trusted set is the attack surface, so it cannot be invisible | A body-less `fn` is host-provided, and `hew check` reports the trusted surface |
| Choosing which functions to lower by walking their bodies | A frame can suspend at a point its body never names: the runtime invokes a discharge on the unwind path. Measured — `refuse` in `examples/chan.hew` | The effect row, which carries it |
| Abstraction over functions — arrow types, lambdas, row polymorphism | **The decision the keystone test forced.** Rust's colouring pain is that `map`, `retry` and `with_timeout` must exist twice, and it is a *human* cost: a machine author writes each one out and does not mind, which is principle 5. But the real reason is sharper. The row is more informative than a body-only analysis only because every callee is known statically (§11, H4) — the one property this design has tested positive on. Row polymorphism turns a call site's row from a set you look up into a constraint you solve, and every hole three adversarial reviews found was a check that approximated. A monomorphic call graph is why the checks are exact | Nothing. Each combinator is written out, per row and per error row it accepts. **Reopen only on evidence**: a corpus where the same combinator exists in enough copies that they demonstrably drift, which content addressing and the variance law are supposed to prevent |
| Tracking linearity only at run time | A double move was caught when it happened, so a path no test took was a path nobody checked — against an adversarial author that is the whole exposure | A flow pass over places (§7a), with the runtime checks kept as the backstop |
| Two states for ownership, moved and live | At a branch join the move rule and the consume rule want opposite answers, so either collapse loses a real error | Three states: `maybe` is its own, and both rules reject it |
| A hash written in hew, as a `fact` | It is unfolded wherever it is used, and a table's proof drowned in multiplications it had no use for | `scatter`, of which a proof knows only that it is a function and in range (§12q) |
| One map type, its structure hidden | The two differ several times over in speed, and only one can say what comes next. That is the author's to weigh | `map` and `ordered` (§12r) |
| Maps in trusted C | What is proved is as fast as the table k-nucleotide had, and the trusted set only shrinks | `core/`, in hew |
| Maps as a library, with generics to write them | A caller's proof would still carry the structure: 60 to 80 times the steps | Built in |
| A B-tree | No faster than sorted blocks, twice the memory, and its proof recurses | Blocks of 128 and a sorted list of them |
| One fixed hash | A cheap one fails on some patterns of key, and a strong one took nearly three times as long on k-nucleotide | Start cheap, and change when a row gets long |
| Remembering the last place looked at, once for the program | A store and a guess on every lookup: k-nucleotide took 7.4 s, and 5.9 s looking twice | Where `has` found it, in the function that asked |
| Bitvectors as the *meaning* of an integer | Chosen because unbounded integers would prove what the hardware does not do. True while overflow was unchecked; every operation now owes that it fits, so integers are sound and the solver can do sums (reverses an earlier entry) | An integer is an integer; bits are a rendering, for masks (§12m) |
| A proof snapshot, `proofs.lock` | `check` believed it, so whoever could edit it could prove anything: a trusted file nobody had listed. It was there because proving was slow, and once a query was no longer pretty-printed to be hashed it saved a fraction of a second a file | Prove it again |
| A digest of the pretty-printed query | The printer abbreviates, so different queries shared a digest and a proof | The solver's own text, all of it |
| Axiomatising a `fact` as a recursive function | Rig 1 found Z3 stalling on exactly that shape | Inlining, which is safe because the fact call graph is acyclic — the specification-position rule paying for itself twice |
| A heap model for field writes | Not needed: records are datatypes, so a field write is a functional update, and static ownership already proved no two live `&mut` reach the same place | A functional update |
| Skipping an obligation the generator cannot express | It launders ignorance into a tick, which is worse than having no verifier | UNMODELLED, counted separately, non-zero exit |
| Wildcard import, with a collision as a hard error | It states a restriction without the mechanism that makes it liveable — the only place to rename was the dependency's own source, which is a fork. Worse, it makes *adding* a declaration a breaking change, contradicting the variance law two sections above. And hew has more names than most languages, because the keystone decision writes each combinator out per row | `use other { a, b as c }`: the importer names what it depends on and resolves its own collisions |
| A lockfile of hashes alone | A hash detects a change and cannot judge it, so every rewording would read as breaking and every genuine weakening as fine | The lock records the canonical signature — the promise — and the solver judges the change |
| Tests as the check on a specification | Written from the spec; share its assumptions | Nothing. Open weakness |
| Fixing specification purity by requiring the *callee's* row to be empty | An effect operation is not a callee and has no row; and `&mut` mutation goes through ownership, not the row. Both exploits survived it | A separate declaration category, `fact` |
| Banning `&mut` to make a `fact` pure | Records are reference-semantics, so mutation never needed `&mut`. Banning assignment is what does the work | Both: assignment for soundness, `&mut` so the signature cannot lie |
| "Structural recursion only" in a `fact` | Nothing in hew can take a list apart, so recursion buys a fact nothing while costing a soundness hole and a check nobody had written | Acyclic fact call graph — exactly checkable, and one rule fewer |
| A depth cap on recursive facts | Bounded but unsound, and it owes a static check forever | As above |
| Banning `/` and `%` in specifications outright | Makes `n * (n + 1) / 2` unstateable, pushing the author to write a *weaker* postcondition — the worse failure | Allowed where the divisor is a non-zero literal; widens when a solver arrives |
| `decreases` as a loop clause only | Recursion escaped it entirely; `has_loop` is per-function and syntactic. A recursive call is a back-edge exactly as a loop is | `decreases` as a signature clause too, with the same two obligations |
| A separate preemption mechanism for recursion | Not needed: the measure is evaluated at every back-edge because termination demands it, so the safepoint is already there. Same trick as the loop, second time it has paid | The `decreases` evaluation at a recursive call |
| Measure variance as a signature-variance dimension | Rig 11: a singleton SCC's measure is named by nothing outside it, so there is no variance to constrain; a multi-member SCC's measure is an interface between its members and needs the whole component re-verified | A compilation-unit rule: the SCC is the unit of re-verification |
| A specification timeout raising `Expired` | It is not a program error: the author wrote no back-edge and no `decreases`, and no declared row should have to name it | `SpecBudget`, uncatchable — **since absorbed into `Interrupted`** |
| Implied error variants (`uses { clock.deadline }` adding `Expired`) | Saved repeating a variant, at the price of a written `fails { }` not being the row. The wrong assumption was not the implication but that interruption is an error variant: it is not decided by the function and has no `when` | `Interrupted` — undeclarable and uncatchable — and memory asked for with `make_room` |
| `Exhausted` raised by every allocation, and a `within` for memory | The first is a row in half of all functions for the few that would handle it. The second forgets all that its body wrote, so a step that changes the solver cannot be undone by it | `make_room`, and running out anywhere else ends the request. `rigs/memory/` |
| A catchable deadline | A callee that catches it and continues makes it advisory; deadlines descend with the call and the scheduler depends on them. Advisory deadlines are a DoS surface | Uncatchable inherited deadline, plus `within` for a budget of your own |
| `WithTimeout` + `defer cancel()`, Go-style | Two things to get right at every site and a release a call site can skip — the `defer` class of mistake already deleted once. Simon's read: "messy and under used in all fairness" | `within { } else { }`, where the release is leaving the block |

## 15. Standing practice

hew is restrictive by default and widened by writing something — declare the
row, name the measure, mark it `fact`. That inversion is why principle 7 is
affordable: there is nothing left for a linter to say, because what it would
have caught is not expressible.

Before adopting a fix, ask whether an underlying assumption can be changed to
dissolve the problem and several others with it. **If a fix adds a rule, look
for the assumption whose removal would delete a rule instead.** Three of the
largest simplifications here came from that question.

## 16. Open questions

In order of how much damage a wrong answer does. All five findings from the
adversarial review are closed; what follows is the project, not a defect list.

1. ~~**A third of the obligations are not proved.**~~ **CLOSED: no
   obligation in the corpus is UNMODELLED.** 394 proved, 1 refuted,
   10 unknown, 0 unmodelled, from 50/79 with 27 unmodelled. See §12c.
   Only `count` still needs cardinality, and nothing in the corpus uses
   it. `match` and `try` remain unmodelled in principle but no corpus
   obligation reaches them.

   What replaces it is **cost**, now largely paid: see §12e. 10
   obligations still exceed the resource limit.
2. ~~**hew's arithmetic semantics is undefined.**~~ **DECIDED: checked,
   with the solver discharging the check wherever it can prove no
   overflow.** See §12b. The profiling says the check is not the cost
   people assume, and the proof obligation is what buys the fast loop
   back. Implementing it immediately found a real bug in the corpus and
   a hole in the language (§16.9), which is the usual pattern.
3. **Specification authorship.** Every mechanism checks implementation
   against specification. None checks the specification. A satisfiable,
   load-bearing, properly discharged, *wrong* precondition passes
   everything. `fact` made specifications more trustworthy to *evaluate*
   and did nothing about whether they say the right thing.
4. **The trusted set, including the toolchain.** Is one-directional variance
   plus a human signature sufficient, or a backdoor with a changelog?
5. **Effect rows stop at the process boundary** — shown concretely by
   Kubernetes-conferred authority. `fork` + `seccomp` (§10) helps where the
   boundary is FFI; it does nothing for authority conferred by a custom
   resource.
6. **A blocked task reaches no safepoint.** Narrowed twice: loops,
   recursion and specification evaluation are all covered now. What remains
   is a task genuinely blocked on a send or receive. Waiting on a channel
   and a timer together is what Rig 5 forbids, so it cannot time itself
   out. A question for the execution model, which does not exist yet.
7. **CoDel's statistic assumes FIFO.** Under EDF the queue is reordered by
   deadline, so minimum sojourn stays near zero while the long-deadline tail
   starves. The admission signal under-reports overload worst in exactly the
   mixed-deadline traffic EDF exists to serve. Falsifiable: two deadline
   classes at 1.2x capacity, measure whether the signal ever fires.
8. ~~**Category variance is stated, not checked.**~~ **Closed** by §17:
   both category variance and the measure-SCC rule are enforced against
   the lockfile, which records component membership.
9. **The lemma library.** If lemmas are bespoke rather than schematic, the
   library is the project and hew is a wrapper. Sample size: three.
10. ~~**Higher-order functions versus the keystone.**~~ **Decided: no
    abstraction over functions.** See §14. The keystone test closed this
    rather than leaving it open — the row is more informative than the
    syntax only because every callee is known statically, so the feature
    that would improve expressiveness is the one that would break the
    only property the design has tested positive on. What remains open is
    the *frame* question (H3), answered below.
11. **Heap frames on the suspend path.** A recursive suspendable function
    must heap-allocate its frame — allocation on the failure path, which
    §14 already flags. The decision is to charge it to the request's
    arena, so exhaustion ends one request rather than the
    process; forbidding recursion in suspendable functions is statically
    checkable today with the SCC machinery, and was rejected for deleting
    a capability the operator needs rather than one the author wants.
    **Designed; there are no arenas and no channels yet.** The grammar has no
   arrow type, no lambda and no higher-order function; §8 does not specify row
   variables. Rust's colouring pain is that `map`, `retry` and `with_timeout`
   must exist twice, and hew has not reached that problem rather than solved
   it. Separately, a recursive coroutine has unbounded suspended state, so it
   must heap-allocate its frame — allocation on the suspend path, which is the
   failure path allocating.
12. **Whether a blocking send breaks the level proof.** Rig 4b modelled
    receive only.
13. **Corpus.** A fair comparison against an established language needs a
    model fluent in hew, and hew has twelve example files.
14. **The thesis.** Is "checkable, not readable" the right frame? Nothing yet
    proposed would falsify it.

**Closed by building, not by arguing.** All five review findings: effects in
specification position (`fact`, §12); termination as a signature obligation
(§12); implied variants making the written row a lie (§9); the linear value
dropped on a deadline (§7); and cooperative cancellation, which rides on the
`decreases` safepoint so a task cannot ignore it (§11). Plus FFI, quarantined
by a forked, `seccomp`-confined child (§10). Each is closed by a measurement
or a running test, and each has a regression example that must not pass the
checker.

9. ~~**Scalar refinement types are not enforced.**~~ **DECIDED and
   implemented: a refinement is checked where a value of that type is
   constructed, and nowhere else.** See §7b.

10. **The corpus has unbounded arithmetic that nobody bounded.** With
    the generator's context bugs fixed, 25 overflow obligations are
    still refuted, concentrated in the two realistic programs:
    `cidr.hew`'s allocator (`at + size` walks a range and can wrap past
    its end) and `dpll.hew`'s solver (trail and level arithmetic). Each
    is a real bug with a witness. They are left standing rather than
    patched, because they are the evidence for §12b's claim that the
    bounds were always owed and never stated — and because fixing
    `cidr.hew` properly needs §16.9 decided first.

11. ~~**A `&mut` function cannot promise what it changed.**~~
    **CLOSED: `old` exists.** See §12i. What remains in `dpll` is two
    loop measures, below.

12. ~~**Two loop measures do not fall on their last iteration.**~~
    **CLOSED.** The measures were right; the generator was wrong. See
    §12j.

