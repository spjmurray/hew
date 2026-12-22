# hew

A sketch of a programming language designed for a machine to write and a
human to trust. Not an acronym — *hew*, to cut and shape something until it
fits.

## The argument

Code doesn't need to be readable. It needs to be **checkable**.

Readability is a stand-in for the thing we actually want: some description
of the code that a person can read and rely on. Source code is the cheapest
such description, because it's also the thing that executes, so it can't
drift from what runs.

The moment a machine writes the code, that stops being the only option — but
only if the alternative description is machine-checked. A dense
implementation plus an English explanation written by the same machine is
the worst case: two artefacts with nothing tying them together, and the
human only ever reads the one that can lie.

So the rule for every design decision:

> Translation you can trust is **derived mechanically from the thing that
> runs**. Anything else is a story.

Give a machine a perfect judge and it will learn to satisfy it. hew is an
attempt to make the judge cheap.

## Design rules

1. **Local reasoning.** The meaning of a line depends only on what's visible
   near it. No global state, no dynamic dispatch, no reflection, no ambient
   authority.
2. **Intent is machine-checked or it doesn't exist.** Contracts live in the
   signature and the compiler discharges them.
3. **One way to write things.** Every stylistic choice is a chance to be
   inconsistent across a file.
4. **Errors are patches, not prose.** The compiler is in a loop with a
   machine; talk to it like one.
5. **Obligations stay decidable.** Every feature is judged on whether it
   keeps proofs inside what an SMT solver does well.

## The language

### Types carry their invariant

```hew
type Prefix = u8 where self <= 32

type Cidr = { base: u32, prefix: Prefix }
  where base & netmask(prefix) == base   // no un-normalised Cidr can exist

pure fn netmask(p: Prefix) -> u32
  ensures ones(result) == p
{
  !0u32 << (32 - p)
}
```

The `where` isn't a validator you remember to call. A value failing it is
not constructible, so nothing downstream re-checks it.

That `ensures` also fails to prove for `p == 0` — a shift by 32. Found at
compile time, not in production.

### The postcondition is the spec

```hew
pure fn covers(outer: Cidr, inner: Cidr) -> bool
pure fn disjoint(a: Cidr, b: Cidr) -> bool

pure fn free(pool: Cidr, taken: Set<Cidr>, want: Prefix, c: Cidr) -> bool
  = covers(pool, c) && c.prefix == want && all t in taken . disjoint(c, t)

fn allocate(pool: Cidr, taken: Set<Cidr>, want: Prefix) -> Cidr | Exhausted
  requires want >= pool.prefix
  ensures match result {
    ok c      => free(pool, taken, want, c)
    Exhausted => no c: Cidr . free(pool, taken, want, c)
  }
{
  ...
}
```

The second branch is the one you can't say elsewhere: returning `Exhausted`
obliges you to prove nothing was available. Both real allocator bugs —
handing out an overlap, and giving up while space remains — become compile
errors.

### Effects are in the signature or they can't happen

```hew
effect cluster {
  read  get(ref: Ref<T>) -> T | NotFound
  write put(ref: Ref<T>, value: T) -> unit | Conflict
}

fn reconcile(req: Ref<Network>) -> unit | Conflict | Exhausted
  uses cluster.read, cluster.write, clock.now
{
  ...
}
```

No `net.dial` in `uses`, so it cannot reach the network — not a convention,
there's no ambient socket to get hold of. Security review is reading `uses`
lines.

### Closures: yes, with conditions

Capture by value only. A closure holding hidden mutable state is action at a
distance wearing a hat.

The effect row goes in the type, which forces effect polymorphism:

```hew
fn map<T, U, e>(xs: Vec<T>, f: fn(T) -> U uses e) -> Vec<U> uses e
```

Without that, every higher-order function either bans effects or launders
them, and `uses` stops meaning anything.

### No `mut`, no `const`

C++'s `const` describes a permission without describing reach — hence
`const_cast`, `mutable` members, and the logical-vs-bitwise argument nobody
wins. Rust's default is the right way round, but `mut` does two unrelated
jobs: "this local is reassigned" and "this changes something the caller can
see".

Only the second matters. A pure function can use a mutable loop counter and
stay pure, because nobody can observe it. **Purity is about observability,
not assignment.** So locals are just assigned, and anything the caller can
see is already in `uses` and the parameter's ownership.

### Errors are a patch

```
error: postcondition not proven — allocate
  obligation  all t in taken . disjoint(result, t)
  counterexample
    pool   10.0.0.0/8
    taken  { 10.0.0.0/24, 10.0.1.0/24 }
    want   24
    result 10.0.1.0/24        <- equals taken[1]
  suggest  line 38: `cursor + size`  ->  `cursor + size * (i + 1)`
```

Emitted as JSON too, with a span and an edit. A model applies the edit and
retries rather than reading prose and guessing.

### Names are a local view of a hash

```hew
use #a3f1c2d9 as Cidr     // pinned content, not a path and a version range
```

Renaming touches nothing. No import churn, no formatting merge conflicts,
and a proof recorded against `#a3f1c2d9` stays valid forever, because the
hash *is* the code.

## Feature ledger

| In | Why |
|---|---|
| Generics over types **and values** | `Array<T, n>` — can't state capacity otherwise |
| Sum types, exhaustive match | The error mechanism. No null, no exceptions |
| Refinement types, `requires`/`ensures` | The point of the exercise |
| Algebraic effects in signatures | Reach becomes visible and enforceable |
| Pure/total split | An `ensures` on a maybe-diverging function is a lie |
| `decreases` clauses | Termination checking for the above |
| Ghost code and named lemmas | The solver sometimes needs a witness handed to it |
| Opaque contracts | Hide a body from the prover or verification time detonates |
| Checked arithmetic | Overflow is a proof obligation, not a wrap |

| Out | Why |
|---|---|
| Inheritance, dynamic dispatch | Can't know what runs |
| Exceptions | Invisible control flow voids every postcondition |
| Reflection, `eval` | Code the checker can't see |
| Shared mutable aliasing | Reach must be bounded by the arguments |
| Operator overloading, implicit conversion | One meaning per symbol |
| Clever overload resolution | If I must simulate the resolver to know the callee, it's wrong |
| Null | `T \| None` |

## Where the work actually is

Not the type system. **The lemma library.**

Unbounded quantifiers are the cliff, and the allocator above walks off it:
`no c: Cidr . free(pool, taken, want, c)` is a claim over four billion
candidates. No solver takes that on trust. It needs a hand-written lemma
proving the cursor sweep covers the space.

That library is the standard library of this language, it's most of the
effort, and it's the part a small model can grind out — because every
attempt is marked.

## Teaching a model to write it

Documentation won't do it. That gets you syntax that looks right and fails
the prover: confidently shaped rubbish.

But no corpus is needed, because the compiler is a free, perfect, infinitely
patient judge. Generate problems, throw candidates at them, keep what
verifies. The reward is "the proof closed", which can't be gamed.

Two accidental gifts in the design:

- **Every failure is a free labelled example.** The structured error names
  the broken obligation, gives a counterexample, suggests an edit. A failed
  attempt is a training pair, not waste.
- **Small models do well with a verifier**, because compute moves to
  inference. Try twenty, keep what checks. Cheap model plus perfect oracle
  beats a big model guessing once.

Seeding: mechanically translate the existing verified piles (Dafny, F*,
mathlib) into hew, and synthesise problems from a grammar of invariants —
ranges, disjointness, ordering, resource counts. Ugly, but it only has to
bootstrap before self-play takes over.

**What it won't learn** is what the spec should be. Deciding that `Exhausted`
ought to prove nothing was free is the whole job, and there's no oracle for
it. You'd get a machine that closes any obligation you hand it, with no
judgement about which ones matter.

Which closes the argument: the property that makes hew safe for a machine to
write is the same property that makes it possible to teach one. Checkable
means trainable. Readable never was.

## Open questions

1. **Who writes the spec?** The unsolved bit. Everything else is downstream.
2. **Where does a spec stop?** Full functional correctness is unbounded
   effort. What's the 80/20 — memory safety and resource bounds, and leave
   business logic to tests?
3. **The boundary.** Parsing untrusted input is the one place a `where`
   must become a real runtime branch. Is `Raw<T>` a distinct type?
4. **Flaky proofs.** Verification that passes today and times out tomorrow
   is a broken build. Do proofs get cached by content hash and committed as
   artefacts?
5. **Churn.** Changing a contract changes its hash, invalidating every
   caller's proof. Honest, or unbearable?
6. **Concurrency.** Untouched. Effects and ownership are a start, but
   specifying interleaving is a different animal.
7. **FFI.** One call into C and every guarantee evaporates. Quarantine with
   a hand-written contract, or refuse entirely?
8. **Do lemmas federate?** Content-addressed proofs are shareable in a way
   source libraries never were.
