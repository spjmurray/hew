#!/usr/bin/env python3
"""hew command line.

    python3 interpreter/hew.py check FILE.hew      static checks only
    python3 interpreter/hew.py run   FILE.hew FN [ARGS...]   check, then call FN

ARGS are parsed as Python literals (ints, strings, lists). Records and
variants must be constructed by a host driver; see tests/run_tests.py.
"""
import ast
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewast import parse, ParseError, LexError          # noqa: E402
from hewast import FnDecl
from hewrun import Checker, Interp, HewError, Raised     # noqa: E402


def load(path):
    src = open(path, encoding="utf-8").read()
    decls = parse(src, path)
    return decls, Checker(decls, path).check()


def main(argv):
    if len(argv) < 3 or argv[1] not in ("check", "run"):
        print(__doc__)
        return 2
    cmd, path = argv[1], argv[2]
    try:
        decls, errs = load(path)
    except (ParseError, LexError) as e:
        print(f"parse error: {e}")
        return 1
    print(f"{path}: {len(decls)} declarations, {len(errs)} static errors")
    # The trusted surface, stated. A body-less `fn` is host-provided and
    # nobody verifies it; DESIGN section 3 says the trusted set is the
    # attack surface, so it is reported rather than left to be noticed.
    # This is a report of fact, not a warning: principle 7.
    trusted = sorted(d.name for d in decls
                     if isinstance(d, FnDecl) and d.body is None)
    if trusted:
        print(f"  trusted (host-provided, unverified): {', '.join(trusted)}")
    for e in errs:
        print(f"  error: {e}")
    if cmd == "check":
        return 1 if errs else 0
    if errs:
        print("refusing to run: static errors")
        return 1
    fn = argv[3]
    args = [ast.literal_eval(a) for a in argv[4:]]
    it = Interp(decls, path)
    try:
        print(f"{fn}({', '.join(map(repr, args))}) = {it.call(fn, args)}")
    except Raised as r:
        print(f"{fn} raised {r.variant} {r.payload}")
    except HewError as e:
        print(f"runtime error: {e}")
        return 1
    print(f"dynamic checks executed: {it.checks}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
