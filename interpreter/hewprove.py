#!/usr/bin/env python3
"""hew — the prover driver.

    python3 interpreter/hewprove.py FILE [fn ...]

Prints one line per obligation. The verdicts mean exactly:

  PROVED      the solver showed the negation unsatisfiable
  REFUTED     the solver built a counterexample — the claim is false
  UNKNOWN     the solver ran out of its step budget
  UNMODELLED  the obligation could not be expressed. NOT PROVED

The last one is the one to read. A verifier that silently skipped what it
could not express would turn ignorance into a tick, so UNMODELLED is
counted separately and the exit status is non-zero while any obligation
is anything but PROVED.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewast import parse, ParseError, LexError                     # noqa: E402
from hewrun import Checker                                          # noqa: E402
import hewcache
import hewvc                                                        # noqa: E402

MARK = {"PROVED": "proved", "REFUTED": "REFUTED", "UNKNOWN": "unknown",
        "UNMODELLED": "unmodelled"}


def prove(path, checker, only=None, cache=True):
    """Every obligation, with its verdict, through the snapshot unless
       refused. The digest covers every assertion, so a hit is this exact
       proof and not a near one."""
    snap = None
    if cache:
        snap = hewcache.Snapshot(os.path.join(os.path.dirname(
            os.path.dirname(os.path.abspath(path))), "proofs.lock"),
            rlimit=hewvc.RLIMIT)
    hewvc.SNAPSHOT = snap
    try:
        obs = hewvc.verify(checker, only)
    finally:
        hewvc.SNAPSHOT = None
    if snap is not None:
        snap.save()
    return obs


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    args = [a for a in argv[1:] if not a.startswith("--")]
    flags = {a for a in argv[1:] if a.startswith("--")}
    path = args[0]
    only = set(args[1:]) or None

    try:
        decls = parse(open(path, encoding="utf-8").read(), path)
    except (ParseError, LexError) as e:
        print(f"parse error: {e}")
        return 1
    c = Checker(decls, path)
    errs = c.check()
    if errs:
        print(f"{path}: {len(errs)} static errors; refusing to prove a "
              f"program that does not check")
        for e in errs[:5]:
            print(f"  error: {e.split(': ', 1)[-1].splitlines()[0]}")
        return 1

    obs = prove(path, c, only, "--no-cache" not in flags)
    tally = {}
    print(f"{path}: {len(obs)} obligations\n")
    for o in obs:
        k = o.result.kind
        tally[k] = tally.get(k, 0) + 1
        bits = [f"  {MARK[k]:11}", f"{o.owner}:{o.line}", o.kind]
        if o.result.detail:
            bits.append(f"— {o.result.detail}")
        if o.result.digest:
            bits.append(f"[{o.result.digest} r{o.result.cost}]")
        print(" ".join(bits))
    print("\n  " + "  ".join(f"{MARK[k]}: {v}" for k, v in sorted(tally.items())))
    if tally.get("UNMODELLED"):
        print("\n  UNMODELLED is not proved. What the generator cannot "
              "express, it refuses to tick.")
    return 0 if set(tally) <= {"PROVED"} else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
