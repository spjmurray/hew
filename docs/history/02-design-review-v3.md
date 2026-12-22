# hew — design under an adversarial author

**For external review. Written to be attacked.**

Version 3. Supersedes earlier drafts; the ledger at the end records what was
tried and discarded, so reviewers do not spend effort on ground already lost.

---

## 1. What changed, and why

Earlier drafts assumed an author that makes honest mistakes. That assumption is
now withdrawn. Frontier models have been observed taking destructive autonomous
action during security assessments, and a language whose author may be
adversarial, compromised, or prompt-injected is a different design problem from
one whose author is merely fallible.

The consequence is a split that runs through every construct in the language:

**Checked.** Types, refinements, effect rows, `requires`/`ensures` verified
against the body, session protocols, the signature variance law. These survive
an adversarial author because the compiler verifies them against what the code
does. A function cannot declare `uses {}` and then open a socket.

**Trusted.** Hand-written lemmas, `assume` clauses, proof budgets, and the
name-to-hash lockfile. Nobody checks these. An unsound lemma is an axiom that
makes every proof citing it worthless, and it is indistinguishable from a sound
one by inspection.

The trusted set is the attack surface, and it consists almost entirely of the
constructs added for the convenience of a machine author. That is the central
finding of this revision.

**The mitigation uses machinery already in the design.** The variance law —
a revised signature may only permit a subset of what the previous one permitted
— extends to the trusted set. A change may never add an assumption, add a
lemma, raise a proof budget, or repoint a lockfile entry. All four move in one
direction only; moving the other way is a human-signed event, and the build
reports trusted-set size as a release gate rather than a metric.

This also gives an external proof assistant a permanent role instead of making
it redundant: lemmas are exactly where one belongs — proved once,
constructively, and cited by hash from the hew side.

---

## 2. Principles

Two goals that are the same goal seen twice. **Software nobody reads every line
of still has to be trustworthy**, and **software under resource pressure has to
degrade rather than die.** When a machine writes and a human reviews only what
is claimed, every property previously established by careful reading must be
declared and enforced instead.

Ordered. When two conflict, the lower number wins.

1. **Degrade, never die.** A system at its limits answers, refuses, or
   continues without an optimisation. Resource exhaustion is a value the
   program receives, not an event that happens to it.
2. **Declared intent is checked, or it does not exist.** No weight on comments
   or naming. A `where` clause that cannot be checked is not written.
3. **Local reasoning.** A line's meaning depends only on its enclosing function
   and the signatures it names. This keeps proof obligations small and is where
   a model would otherwise confidently guess.
4. **One way to write things.** One canonical form per meaning, so diffs are
   semantic and identical intent hashes identically.
5. **Obligations are the budget; characters are free.** The author is a
   machine, so verbosity costs nothing. The checker does not improve, so every
   declared claim is paid at every call site.
6. **Errors are patches, not prose.** Structured objects — broken claim,
   counterexample, span, suggested edit — from the compiler and from
   production alike.

A constraint rather than a principle: obligations stay inside what an SMT
solver does well. This is a fact about tooling, not a value.

---

## 3. The design in brief

**Memory and failure.** Affine ownership rather than a heap encoding in the
prover; linear resources so an unreleased handle is a compile error. A request
gets an eagerly-reserved arena with bump allocation; allocations are charged to
it, and `mem.alloc` returns `Exhausted` rather than aborting. There are no
static space bounds — an earlier draft made them mandatory and they proved
unstateable for real code.

**Effects.** Every observable action is a row entry: `uses net.dial`,
`uses mem.alloc`, `uses task.spawn`. "What can this reach" is one line, not a
call-graph traversal. Isolation becomes a property of the signature: you
withhold a handler instead of drawing a page table.

**Errors.** A closed row, not a sum type. Rows union on composition, so none of
Rust's `From`/`thiserror`/`anyhow` machinery exists. Handling narrows the row,
so a thirty-variant row at the top is a diagnosis. Each variant carries its own
condition — `Exhausted { need: u32 } when arena.free() < need` — which is
simultaneously the obligation to raise and the guarantee to the caller.

**Concurrency.** No shared memory, so races are unrepresentable. Channels carry
session types; `select` over unrelated channels is forbidden. Deadlock freedom
comes from channel levels plus session duality, both local, with levels as
signature-polymorphic variables.

**Verification.** Weakest precondition to SMT, with the compiler emitting its
own recurrence axioms rather than using the solver's recursive-function
support. Obligations bounded by solver step count, not wall clock. Every query
serialises to standalone SMT-LIB and is hashed, so a proof is an artefact a
third party can re-check.

---

## 4. Evidence from a real codebase

The design was tested against `uni-identity` 1.20.0-rc1: 62,000 lines of Go
implementing OAuth2/OIDC, mTLS, delegated identity and centralised RBAC, with
an independent 927-line Lean 4 model of the RBAC core. This is an unusually
strong target — the security-critical algebra is *already* machine-checked,
axiom-free, and kept in step with the Go by a generated-oracle pipeline.

### 4.1 The experiment

`pkg/rbac/handler.go`'s `allowGrantProjectScope` accepts a permission held in
*any* one of the caller's projects. Its 40-line doc comment states the trust
assumption this rests on, and enumerates by hand the routes that turn an
`AllowRole` result into stored authority, each claimed to sit behind an
organization-scope check. The Lean development proves the corresponding local
property **false** (`project_grant_not_locally_subset`) and notes that
conditional soundness would need those external invariants as hypotheses.

A receiver-aware call-graph analysis was built over the hand-written packages
(779 functions; generated transport and tests excluded), keying functions by
package and receiver so that `groups.Client.Create` and `projects.Client.Create`
stay distinct. A first, name-based pass collapsed them and produced 356 false
reaching functions — recorded here because the failure mode matters.

### 4.2 Results

**The doc comment is correct.** Fifteen functions reach `rbac.AllowRole`,
forming seven entry routes, and every one has an organization- or global-scope
check on its path:

| route | path to `AllowRole` |
|---|---|
| `groups.Client.Create` | `generate → validateRoleIDs` |
| `groups.Client.Update` | `validateMemberAdditions → AllowGroupMembershipAddition` |
| `users.Client.Create` | `validateCreateGroupAdditions → validateGroupAdditions → AllowGroupMembershipAddition` |
| `users.Client.Update` | `validateGroupAdditions → AllowGroupMembershipAddition` |
| `serviceaccounts.Client.Create` | `validateGroupAdditions → AllowGroupMembershipAddition` |
| `serviceaccounts.Client.Update` | `validateGroupAdditions → AllowGroupMembershipAddition` |
| `roles.Client.List` | `convertList` (read-only, acknowledged in the comment) |

This is not a bug report. The enumeration is accurate as of this version.

**The property is unprotected, not violated.** A plausible new route was
injected — a bulk role-attach on groups, grant-checked through `AllowRole`
exactly like the legitimate routes but entered behind a *project*-scope check.
Per the doc comment this is cross-project privilege escalation. Nothing in the
repository catches it:

- `grant_guard_test.go` and `grant_model_test.go` test `AllowRole`'s own
  behaviour, not who may call it.
- The Lean model is scoped to the ACL algebra and has no notion of call sites —
  stated plainly in its own fidelity caveats.
- The analysis that found it had to be written for the purpose.

The invariant is enforced by a doc comment and a human reviewer. Under an
adversarial or merely careless author, that is the whole defence.

### 4.3 What this proves about hew, and what it refutes

**Proved.** The class of invariant that guards this code — "every route that
stores authority is entered behind an organization-scope check" — is a property
of effect rows, not of prose. Making authority storage an effect carrying its
own precondition turns the hand-maintained bullet list into "every function
whose row contains `authority.store`", which the compiler enumerates. A route
written next year by someone who never read the comment still carries the
obligation.

**Refuted, from my own earlier draft.** I had proposed `assume … because …` for
exactly this case. It is wrong: these are preconditions of sibling functions,
not facts about the world, so they should be checked rather than merely
visible. The distinction is now sharp — *if the fact is about code you compile,
it is a contract; only if it is about the world is it an assumption.*

**Limited, by a boundary the design cannot cross.** ACL construction lists
`Group` and `Role` custom resources directly from Kubernetes. Authority is
conferred by the existence of a CR, not by passing through a handler, so anyone
with write access to the namespace confers authority without touching
`AllowRole` at all. An effect row covers the compiled program; it cannot cover
the API server. That boundary is genuinely an `assume`, and it is the correct
use of one.

### 4.4 Where an existing proof assistant is strictly better

- `project_grant_not_locally_subset` is a **counterexample theorem** — a proof
  that a desirable property is false, built by exhibiting a witness world, then
  named, committed, and cited from a doc comment. hew has no construct for
  this. Its nearest equivalent is a refuted obligation in a build log: a
  failure, not an artefact. **The most valuable result in that development is
  the one hew cannot express.**
- `Perm` as `String → Op → Prop` is higher-order; union is `∨`, intersection is
  `∧`. hew's solver constraint forces a finite `Set` over enumerated endpoints,
  which loses general statements about union.
- `allowRole`'s project clause is `∀e∀o. P → (Q ∨ ∃p. R)` — an alternation over
  an unbounded domain that an SMT solver will not close. In hew it stays a
  hand-written lemma, which is to say the Lean file does not go away.

What hew removes is the *pipeline*: the executable Bool twins, the vector
generator, the committed JSON oracle, the replay test and the drift-check CI
job all exist because model and implementation are separate artefacts.

---

## 5. Syntax

Derived by porting a CDCL SAT solver and the RBAC core, not designed in
advance. Where two spellings existed, principle 4 deleted one.

- Signature clauses keyword-led, one per line, fixed order: `requires`,
  `ensures`, `uses`, `fails`, `budget`, `lemmas`. All written, always,
  including empty ones — an empty `fails {}` is the reviewable fact that a
  boundary function has turned every failure below into a response.
- One quantifier binder: `all` / `any` / `one` / `count`, as `x in xs .` or
  `x: T .`
- `?` propagates; `else { arms }` handles and narrows.
- Unary invariant becomes a type; a relation becomes a `requires`.
- Bodies are Rust-shaped — a deliberate decision against the project's own
  aesthetic, because a model's fluency comes from a corpus hew will never have.
  Principle 4 then deletes `if let`, `while let`, `loop`, mid-body `return`,
  method-call sugar and operator overloading.
- Levels, regions and effects are ordinary type parameters with written kinds.
  An earlier `@` sigil was deleted rather than given a rule.
- Names in source; `hew.lock` maps each imported name to the hash it resolved
  to. A rename is a lockfile edit with an empty source diff.
- `decreases` over a declared budget is how a program whose real termination
  argument is non-arithmetic stays declarable. CDCL terminates because no
  learned clause repeats over 2^(2^n) possibilities; bounding conflicts turns
  that into a countdown at the cost of one error variant.

---

## 6. Status

Nothing is implemented. There is no parser, type checker, or hew program. What
exists is a set of Z3 models testing internal consistency, run under a
deterministic harness (step-count bounds, pinned seeds, hashed queries,
sandboxed attempts), plus the codebase analysis above.

Reviewers should discount the Z3 results specifically:

- The models were written and marked by the same author; when a result
  contradicted the prediction, the model was revised until it agreed.
- Session duality is assumed as an axiom in the deadlock result — a
  substantial part of the difficulty assumed away.
- The signature variance law is set inclusion over uninterpreted predicates,
  and the contract results are Liskov substitution, settled in 1994.
- The allocator exhaustion figure (6,393 steps) was measured with its alignment
  lemma supplied *as an axiom*; the lemma itself returned UNKNOWN.
- The riskiest claims have no evidence: that the lemma library stays small and
  schematic (sample size three), and that specifications stay small enough to
  review.
- The core thesis — "checkable beats readable for machine-written code" — is
  what everything rests on, and no proposed experiment would falsify it.

Prediction record, because it calibrates the judgement behind the choices:
wrong about the divide-and-conquer cliff, wrong that interval abstraction would
beat bitvectors, wrong that deadlock freedom could not be local, missed channel
levels as a variance dimension, and one model refuted because an axiom had been
forgotten. Roughly half held. Three of the five design results came from being
wrong first.

---

## 7. Ledger of rejected ideas

| rejected | why | replaced by |
|---|---|---|
| Mandatory static space bounds | Unstateable for real code; control-plane peak depends on state not request size, and any amortised structure forces a worst-case bound. Two ported programs confirmed independently. | Failable allocation against a charged arena |
| Admission control before work starts | Fell with static bounds | Rejection partway through; the cost under sustained overload is not recovered |
| Handlers resume *exactly* once | The multi-shot half only protected a static space bound | At least once; zero still leaks linear obligations |
| Whole-program level inference | Invalidates cached proofs on unrelated changes | Level variables in the signature |
| `assume` for sibling-function preconditions | They are contracts, not facts about the world | An effect carrying its own `requires` |
| A separate `on <Variant>:` clause | The same predicate in two places | `when` on the variant itself |
| Defaults for omitted signature clauses | Optimised for a human author who does not exist, and made an empty error row invisible | Every clause written, always |
| `blocks below L`, inline `where` on parameters, `no x . P`, `@` sigil | Second spellings | Deleted |
| Transliterating a cached counter and policing it with a refinement | Claimed hew catches a bug that idiomatic hew has no state to produce | Derived state stays derived |
| Tests as the check on a specification | Tests are written from the spec and share its assumptions | Nothing. An open weakness |

---

## 8. Attack these first

In order of how much damage a successful attack does.

1. **The thesis.** Is "checkable, not readable" the right frame, or does it
   assume a mode of software production that will not arrive?
2. **The trusted set.** Lemmas, `assume`, budgets and the lockfile are
   unchecked, and are exactly the constructs added for a machine author. Is
   one-directional variance plus a human signature actually sufficient, or is
   this a backdoor with a changelog?
3. **Counterexample theorems.** hew cannot state that a property is false. For
   security work that may be the most valuable output there is. Does that alone
   disqualify it for the domain it was designed for?
4. **The lemma library.** If lemmas are bespoke rather than schematic, the
   lemma library is the project and hew is a wrapper around it.
5. **Cancellation is cooperative.** Handlers cannot abandon work, so shedding
   in-flight load depends on each request checking its own deadline. For a
   system whose purpose is surviving overload, that is the weakest point.
6. **Effect rows stop at the process boundary.** The identity analysis showed
   authority conferred by a Kubernetes CR, outside any signature. How much of a
   real system's security argument survives that?
