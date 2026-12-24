#!/usr/bin/env python3
"""Look for a proof that is kept and should not have been.

    python3 tests/fuzzcache.py [N] [SEED]
    python3 tests/fuzzcache.py [N] [SEED] --break    # show it can find one

Take a program of the corpus and prove it. Change one thing in it: a number,
or a comparison, in a body, a contract, a fact or a type. Then what the kept
proofs leave unproved must be exactly what a prover with nothing kept does.
`--break` has the cache forget each kind of thing it notes, one at a time,
and each must be noticed.
"""
import copy
import glob
import os
import random
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))

import hewcache                                                    # noqa: E402
import hewmod                                                      # noqa: E402
import hewvc                                                       # noqa: E402
from hewast import Bin, Lit                                        # noqa: E402
from hewrun import Checker, walk                                   # noqa: E402

FLIP = {"<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "<=", "!=": "<"}
SLOW = ("grabbag", "midi", "heapsort", "vacid")


def corpus():
    return [p for p in sorted(glob.glob(os.path.join(ROOT, "examples", "*.hew")))
            if os.path.getsize(p) < 6000
            and not any(s in p for s in SLOW)]


def places(decls):
    """Everything in a program that one change can be made to."""
    return [n for d in decls for n in walk(d)
            if isinstance(n, Bin) and n.op in FLIP
            or isinstance(n, Lit) and type(n.value) is int]


def change(n, r):
    if isinstance(n, Bin):
        n.op = FLIP[n.op]
    else:
        n.value = max(0, n.value + r.choice((-1, 1, 7)))


def left(checker, proofs=None):
    return sorted((o.owner, o.kind, int(o.line), o.result.kind)
                  for o in hewvc.verify(checker, workers=1, written=False,
                                        proofs=proofs)
                  if o.result.kind != "PROVED")


def checked(decls, path):
    c = Checker(decls, path)
    c.check()
    return c


def fuzz(n, seed, forget=None, verbose=False, first=False):
    """(wrong, changes tried, proofs reused)."""
    wrong, tried, reused = [], 0, 0
    keep, kept = hewcache.Proofs.keep, hewcache.Proofs.holds
    if forget:
        hewcache.Proofs.keep = lambda self, job, log: keep(
            self, job, {(w, k) for w, k in log if w != forget})
    was, warm = os.environ.get("XDG_CACHE_HOME"), {}

    def holds(self, job):
        nonlocal reused
        yes = kept(self, job)
        reused += yes
        return yes
    hewcache.Proofs.holds = holds
    try:
        with tempfile.TemporaryDirectory() as t:
            os.environ["XDG_CACHE_HOME"] = t
            for k in range(n):
                r = random.Random(f"{seed}/{k}")
                path = r.choice(corpus())
                try:
                    decls = hewmod.load(path)
                except Exception:
                    continue
                if path not in warm:
                    c = checked(copy.deepcopy(decls), path)
                    warm[path] = not c.errors
                    if not c.errors:
                        left(c, hewcache.Proofs(c))
                ps = places(decls)
                if not warm[path] or not ps:
                    continue
                n_ = r.choice(ps)
                change(n_, r)
                c = checked(decls, path)
                if c.errors:
                    continue
                tried += 1
                a, b = left(c, hewcache.Proofs(c)), left(c)
                if verbose:
                    print(os.path.basename(path), n_.line, len(b), a == b)
                if a != b:
                    wrong.append((path, n_.line, a, b))
                    if first:
                        break
    finally:
        hewcache.Proofs.keep, hewcache.Proofs.holds = keep, kept
        if was is None:
            os.environ.pop("XDG_CACHE_HOME", None)
        else:
            os.environ["XDG_CACHE_HOME"] = was
    return wrong, tried, reused


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("-")]
    n, seed = int(a[0]) if a else 60, a[1] if len(a) > 1 else "hew"
    if "--break" in sys.argv:
        missed = 0
        for what in ("fns", "types"):
            w, tried, _ = fuzz(n, seed, what, first=True)
            missed += not w
            print(f"  {'caught' if w else 'MISSED'}  {what} forgotten: after "
                  f"{tried} changes", flush=True)
        sys.exit(1 if missed else 0)
    w, tried, reused = fuzz(n, seed, None, "-v" in sys.argv)
    for path, line, a, b in w[:5]:
        print(f"{path}:{line}: kept proofs leave {a}, and there is {b}")
    print(f"{tried} changes, {reused} proofs reused, {len(w)} wrongly")
    sys.exit(1 if w else 0)
