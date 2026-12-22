# hew — adversarial review response

Review of *hew — design under an adversarial author*, version 3.

Attacking where the document isn't braced. §8 is prepared ground, so the items
below are mostly not on it.

---

## 1. The variance law doesn't hold the checked set together

The law constrains four trusted constructs, but the cheap evasion lives in the
checked set.

Strengthening a `requires` narrows what a signature permits, so it satisfies the
variance law, while pushing the obligation onto callers. Repeat until it reaches
a boundary function, where it becomes an `assume`, a runtime check, or nothing.
Per-signature monotonicity does not compose into a global property.

Vacuity is not addressed anywhere. `requires false` is checked, sound and
worthless. The compiler cannot distinguish a precondition that is genuinely
needed from one that exists to make the obligation disappear.

An adversarial author never has to touch the trusted set at all.

## 2. The trusted-set enumeration is incomplete

Absent from it: the compiler, the WP-to-SMT encoder, the normaliser behind
content addressing, and the solver.

Hashing a query and letting a third party re-check it proves that query is
UNSAT. It proves nothing about whether the query faithfully encodes the source
obligation.

Larger still is the seam §4.4 creates. The Lean lemma's hypotheses are stated in
Lean; the effect row's guarantee is stated in hew; nothing checks they are the
same proposition. That join carries the entire composed security argument and it
is unchecked prose.

The threat model is also inconsistent and never stated: adversarial author,
honest toolchain. If the machine writes the code, eventually it writes the
compiler.

## 3. Principle 1 is ordered first and the design does not deliver it

Static bounds gone. Admission control gone — "the cost under sustained overload
is not recovered". Cancellation cooperative.

That is a system which dies under sustained overload while returning error
values politely. Principle 1 has been traded away twice in the ledger and is
doing no work in the current design. Either demote it, or state plainly that the
memory and failure model was built for a principle that no longer stands.

## 4. Principle 5 conflicts with the trusted-set mitigation

"Characters are free" is true for the writer and false for the reader, and the
reader is the sole defence for everything trusted.

Mandatory empty clauses, plus written kinds on level, region and effect
parameters, inflate exactly the artefact a human must read to sign off a lemma
addition. §6 concedes there is no evidence that specifications stay reviewable.
That concession invalidates the mitigation proposed in §1. The document treats
the two as independent.

## 5. §4 does not reach its conclusion

What it demonstrates: a bespoke analysis found what a doc comment claimed, and
an injected route went uncaught. That part is solid.

What it asserts: that `authority.store` carrying its own precondition catches
the injected route. For the compiler to reject it, "caller holds org scope" must
be a value tracked in types from JWT, through deserialised request context, to
handler. That plumbing is the hard part and is unaddressed.

§4.2 is evidence. §4.3 is a sketch. They are written in the same register.

## 6. The self-discounting in §6 doesn't discount

"The model was revised until it agreed" means the Z3 results carry no evidential
weight — yet 6,393 steps is still quoted. Listing a bias does not neutralise it.

The prediction record inherits the same flaw: same author, no pre-registration.
It cannot calibrate anything.

Separately: §5 says the syntax was derived by porting a CDCL solver and the RBAC
core; §6 says no hew program exists. Both cannot be strong.

## 7. Your #3 is mis-ranked

Counterexample theorems are a missing construct, not a boundary.
`refutes P with witness w`, checked by verifying the witness falsifies P, uses
machinery already in the design. Cheap. It should not be third on the list.

---

## On the document itself

Conceding the weak points in your own terms, then naming the order of attack,
controls the engagement. The ledger's "why" column is one sentence per rejected
idea, which rules alternatives out of scope faster than a reviewer can check the
reasoning. It reads as rigour and functions as armour.

## If one thing gets fixed first

Vacuity and obligation-pushing. It is the only item here that breaks the
checked/trusted split the whole revision is built on.
