# hew — hostile review

Review of *hew — design document*, 2026-09-18.
Written adversarially on request: the brief was to attack, not to balance.

---

## Verdict

The thesis is worth pursuing. The language is the most expensive possible way to test it. The document's honesty is doing work that design changes should be doing.

That last point is the meta-attack and it comes first.

"What this evidence is not" and the prediction record are the best-written sections in the document, and they change nothing. Not one feature is dropped, deferred, or reduced as a consequence of the discounting. Pre-emptive candour that leaves the design untouched is armour, not epistemics. A reviewer reads "the core thesis is untested, no experiment proposed here would falsify it" and then finds fifteen pages of downstream commitments built anyway.

The test to apply to the next revision: name one thing the honesty sections caused you to change.

---

## Strengths

Three ideas here are good, and none of them requires a language.

**The signature variance law.** Collapsing narrowing-a-precondition, raising-a-budget, adding-an-effect and raising-a-channel-level into a single violation, detectable from two contract versions alone without consulting callers, is the strongest idea in the document. It generalises to declarations not yet designed. It applies to any existing IDL or contract format today.

**Effect rows as a security-review primitive.** "What can this function reach" answered by reading one line instead of traversing a call graph, with the empty row meaning inert, is a real reduction in review cost. Isolation as a property of a signature rather than a page table is the right framing.

**Admission control from a proved bound.** The diagnosis is correct and well argued: OOMKill is the failure discovered at the wrong time, every mitigation in common use is a heap-pressure heuristic, and converting a kill into a collection death spiral punishes requests that were already admitted. Rejecting before the first allocation, in constant time, touching only new arrivals, is the only route to a bound statable in a latency budget.

All three are separable from hew and testable against real systems within a year.

---

## Attacks, ordered by damage

### 1. There is no syntax in this document

Fifteen pages arguing that a reviewer should read the signature and skip the body, and not one signature is shown. This is the cheapest omission to fix and its absence is the most suspicious thing in the document.

A hew signature must carry: refinement predicates on its argument types, requires and ensures, an effect row, a level variable, peak and retained as functions of n, a proof budget, a deadline, and a session type on any endpoint it holds. The unexamined claim is that this is cheaper to read than the body it replaces. Until it is written down, neither author nor reviewer can tell.

### 2. Readability is relocated, not eliminated

The purpose section says code does not need to be readable. Open Questions concedes the specification must be small enough for a person to read, and that a confidently wrong `ensures` is the worst artefact the system can produce, because it ships with a proof and a green build.

Both cannot hold. The actual claim is that specifications are more readable per unit of trust than implementations. That is a quantitative claim, and there is no evidence for it anywhere in the document.

### 3. The economics run backwards

If models write implementations abundantly, they write specifications abundantly too. The same forces apply.

Either the human hand-writes every annotation — in which case the annotation burden is not a cost accepted in exchange for a property, it is the entire cost, and humans do the hard part while machines do the easy part — or the machine writes the specification and the trust problem has moved without shrinking.

The document files this as an open question. It is not an open question. It is the premise, and the premise is unresolved.

### 4. Admission control has a chicken-and-egg problem

The bound is computed from the request's declared size. Declared by an adversary, in a `Raw<T>` that has not been validated.

Validating variable-length data is the unresolved wire-format problem, and the document states that for very large collections the validating scan *is* the request. So: admission needs a bound, the bound needs the parse, the parse is the work being declined.

The parser sits second in the benchmark order, which suggests this is half-known, but the admission control section reads as settled and is not.

### 5. peak(n) and retained(n) assume space is a function of request size

In control planes it usually is not. It is a function of pool occupancy, downstream response size, current topology — state not present in the request and not known at admission.

Bounding by worst case over the whole state space over-reserves uselessly. Bounding by anything narrower is not discharged at admission time. CIDR allocation, the worked example the design grew around, is unusually well-behaved in precisely this respect, which is exactly the way a founding example misleads.

### 6. The escape hatch violates the invariant the language rests on

Supervision at region granularity kills the request's arena. Killing an arena drops the continuation's linear obligations without consuming them — which is precisely the zero-shot handler failure the document rejects, where the continuation's linear obligations are captured and dropped, leaking any socket or lock live at the suspension point.

So the leak-freedom guarantee holds in the mode where nothing goes wrong, and the failure path abandons it. Either supervision runs the obligations, in which case it is cooperative and can itself be wedged, or the claim needs qualifying to "no leaks except on the path taken when things break", which is a materially weaker claim.

### 7. Levels forbid the topology the target workloads actually have

A genuine three-way cycle has no valid level assignment, so a scheduler talking to a placement service and a quota service must collapse into one task owning the conversation. In the systems this language is scoped for, those are three services, three teams, three repositories, three deployment lifecycles.

And the document concedes that pairwise session types cannot state an invariant spanning three services, while projecting from a global protocol reintroduces a whole-program artefact that content addressing cannot tolerate.

The concurrency model is therefore strong inside a process and silent at exactly the boundary where distributed control planes live. That is the scope statement undercutting itself.

### 8. "Identical intent produces identical hashes" is false

Two logically equivalent `where` clauses written with different syntax hash differently and cache separately. Canonicalising refinement predicates is not a style problem solvable by rule 3; it is undecidable in general.

This weakens proof caching, and it weakens the "copying is expensive, generalising is cheap, the cheap path is the correct path by construction" argument — which is load-bearing for the claim that a machine author will be steered correctly by the design rather than by exhortation.

### 9. Churn against content addressing, with "no data" attached

Contracts here have seven components. Rich contracts change constantly. Every change to one invalidates every caller's proof.

Cache hit rate during active development could approach zero, which would make the system unusable at exactly the moment a model is iterating — the central use case. Unison's experience says nothing here, because Unison is not re-proving anything on a rename.

"Honest, or unbearable — no data" is the correct summary and it is a first-order risk, not an open question at the back.

### 10. The evidence inverts

The results that closed are known theory. The variance law is set inclusion over uninterpreted predicates and Liskov substitution, settled in 1994, as the document says. Levels plus duality giving a decreasing rank on cycles of length two to six is Kobayashi. Step counts attached to settled theorems convey nothing.

The one genuinely novel obligation — the allocator's alignment lemma — returned UNKNOWN, and the headline 6,393-step exhaustion figure assumes it as an axiom.

So the parts with results are the parts that were not in doubt, and the part in doubt has no result. The document says this. It should be at the front, and it should change the build order.

### 11. Cancellation is gone, in a load-shedding system

Exactly-once resumption makes all stop-what-you-are-doing control flow cooperative, and any operation that cannot check its deadline promptly is a latency hole that cannot be interrupted.

The single most valuable operator action in a control plane under pressure is killing in-flight work. hew structurally cannot do it. This is listed as a cost of the handler design; it is better understood as an operational property of the runtime, and it is in tension with the entire graceful-degradation argument that motivates regions and admission control in the first place.

### 12. Nobody has priced OOMKill as a problem

Eager reservation means requests equals limits equals worst case, permanently, for every service, against the incumbent: a Go process that gets killed occasionally and restarts in a couple of hundred milliseconds.

The document lists this as the fifth thing a reviewer should attack. It is higher than fifth. It is the one that decides whether anything ships, because it is the only attack whose outcome is decided by someone other than the author.

---

## Two omissions

**No comparison to the obvious baseline.** Rust gives memory safety with near-zero annotation. The marginal value of hew over Rust is therefore: resource bounds, effect rows, session types, determinism and replay. The document never states this, so it never has to argue that the margin justifies a borrow checker, an effect system, a VC generator, a region allocator, a zero-copy codec and a deterministic runtime — six projects, by its own build-order section.

**No falsification experiment.** The document says no experiment proposed here would falsify the thesis, and then proposes none. A design document whose central claim is unfalsifiable by its own admission has one job in the next revision.

---

## What to do instead

Do not build the tree-walking interpreter first.

Take a service you already own with real concurrency and real allocation. Hand-write hew signatures for its public surface. No compiler, no solver, no parser, no runtime — just the signature language, written out by hand, in whatever syntax you are going to defend.

Then measure two things:

1. How long the annotation took, per function, in wall-clock time.
2. Whether a reviewer who does not know the service can answer real questions about it from the signatures alone.

That is a weekend. It attacks item one on your own reviewer's list, it forces the syntax onto the page, and it is the only experiment available that can falsify the thesis rather than assume it.

If the signatures turn out to be longer and harder to read than the bodies, the project is over for the cost of two days. That is the correct order to discover it in.
