"""A proof snapshot.

A discharged query is an artefact. Its SMT-LIB form is already hashed
(hewvc.discharge), the hash is stable across runs and machines because
the solver is pinned and seeded, and the expensive ones take minutes.
Re-deriving them on every run is the whole reason verification feels
slow enough to skip, and a check people skip is not a check.

So: record the verdict against the digest, and on a later run reuse it
when the digest still matches. The digest covers every assertion in the
query — axioms, hypotheses and the negated goal — so any change to the
program, its contracts or the generator changes it, and a stale entry
cannot be hit by accident.

UNKNOWN is recorded too, but only ever reused at the SAME resource
limit. "This query did not finish within 2,000,000 steps" is as
reproducible as a proof and as expensive to rediscover — and the
unknowns are the slow ones, so not recording them left the cache
saving almost nothing. Tying reuse to the limit keeps it honest:
raise the budget and every unknown is retried, which is exactly when
you would want it retried. An UNKNOWN is still not a pass, and is
still counted against.

Nothing from a different solver version is reused. A proof is only
reproducible against the solver that found it, so an entry whose
`solver` field does not match is ignored and the query is re-run.
Fail closed.

The file is sorted and one line per entry, so a diff shows exactly which
proofs changed when a contract did — which is the point.
"""
from __future__ import annotations
import os

HEADER = [
    "# hew proof snapshot — generated, do not edit by hand.",
    "# A line is: digest verdict cost solver rlimit",
    "# Reused only when the digest AND the solver version both match.",
    "# UNKNOWN is reused only at the same rlimit. It is not a pass.",
]


def solver_id():
    try:
        import z3
        return "z3-" + ".".join(str(x) for x in z3.get_version())
    except Exception:                               # pragma: no cover
        return "z3-unknown"


class Snapshot:
    def __init__(self, path, rlimit=0):
        self.path = path
        self.rlimit = str(rlimit)
        self.entries = {}       # digest -> (verdict, cost, solver, rlimit)
        self.hits = 0
        self.added = 0
        self.me = solver_id()
        self.load()

    def load(self):
        if not self.path or not os.path.exists(self.path):
            return
        with open(self.path) as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#"):
                    continue
                parts = line.split()
                if len(parts) != 5:
                    continue                        # malformed: ignore, re-run
                digest, verdict, cost, solver, rl = parts
                if verdict not in ("PROVED", "REFUTED", "UNKNOWN"):
                    continue
                self.entries[digest] = (verdict, cost, solver, rl)

    def get(self, digest):
        """The recorded verdict, or None to run the query."""
        e = self.entries.get(digest)
        if e is None or e[2] != self.me:
            return None
        # A verdict of UNKNOWN is only ever about the budget it was
        # found under, so it is reused under that budget and no other.
        if e[0] == "UNKNOWN" and e[3] != self.rlimit:
            return None
        self.hits += 1
        return e

    def put(self, digest, verdict, cost):
        if verdict not in ("PROVED", "REFUTED", "UNKNOWN"):
            return
        prev = self.entries.get(digest)
        self.entries[digest] = (verdict, str(cost), self.me, self.rlimit)
        if prev is None or prev != self.entries[digest]:
            self.added += 1

    def save(self):
        if not self.path:
            return
        with open(self.path, "w") as f:
            for h in HEADER:
                f.write(h + "\n")
            for digest in sorted(self.entries):
                verdict, cost, solver, rl = self.entries[digest]
                f.write(f"{digest} {verdict} {cost} {solver} {rl}\n")
