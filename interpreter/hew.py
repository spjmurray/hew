#!/usr/bin/env python3
"""hew command line.

    python3 interpreter/hew.py check FILE.hew      static checks, then the proofs
    python3 interpreter/hew.py run   FILE.hew FN [ARGS...]   check, then call FN

`check` passes only if every obligation is PROVED. Without a solver it
fails: a program nobody could check has not been checked. `hewprove.py`
lists every obligation; this lists the ones that are not proved.

`run` needs only the static checks, because it traps on any obligation
that does not hold.

ARGS are parsed as Python literals (ints, strings, lists). Records and
variants must be constructed by a host driver; see tests/run_tests.py.
"""
import ast
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewast import FnDecl, at                            # noqa: E402
from hewmod import ModuleError, program, standard                  # noqa: E402
from hewrun import Interp, HewError, Raised, Record              # noqa: E402


def unproved(path, checker):
    """What stands between this program and a pass."""
    try:
        import z3                                        # noqa: F401
        from hewcache import Proofs
        from hewvc import verify
    except ImportError:
        return ["no solver, so nothing is proved: pip install z3-solver"]
    return [f"{at(path, o.line)}: {o.result.kind} {o.kind} in {o.owner}"
            + (f": {o.note}" if o.note else "")
            for o in verify(checker, written=False, proofs=Proofs(checker))
            if o.result.kind != "PROVED"]


def read(into, most):
    got = os.read(0, most)
    into.extend(Record("Byte", {"b": b}) for b in got)
    return len(got)


def write(xs, lo, hi):
    sys.stdout.flush()
    left = bytes(x.fields["b"] for x in xs[lo:hi])
    while left:
        left = left[os.write(1, left):]
    return True


# What `std/` declares and does not define.
HOST = {"io.read": read, "io.write": write}


def main(argv):
    if len(argv) < 3 or argv[1] not in ("check", "run"):
        print(__doc__)
        return 2
    cmd, path = argv[1], argv[2]
    try:
        decls, checker = program(path)
    except ModuleError as e:
        print(f"error: {e}")
        return 1
    errs = checker.errors
    # `run FILE main` is a program: standard output is its own.
    say = sys.stderr if argv[1:2] == ["run"] and argv[3:4] == ["main"] \
        else sys.stdout
    print(f"{path}: {len(decls)} declarations, {len(errs)} static errors",
          file=say)
    # The trusted surface, stated. A body-less `fn` is host-provided and
    # nobody verifies it; DESIGN section 3 says the trusted set is the
    # attack surface, so it is reported rather than left to be noticed.
    # This is a report of fact, not a warning: principle 7.
    trusted = sorted(d.name for d in decls
                     if isinstance(d, FnDecl) and d.body is None)
    if trusted:
        print(f"  trusted (host-provided, unverified): {', '.join(trusted)}",
              file=say)
    for e in errs:
        print(f"  error: {e}")
    if cmd == "check":
        if errs:
            return 1
        bad = unproved(path, checker)
        for b in bad:
            print(f"  error: {b}")
        print("  not proved" if bad else "  proved")
        return 1 if bad else 0
    if errs:
        print("refusing to run: static errors")
        return 1
    fn = argv[3]
    args = [ast.literal_eval(a) for a in argv[4:]]
    it = Interp(decls, path)
    for d in decls:
        if isinstance(d, FnDecl) and standard(d) in HOST:
            it.provide(d.name, HOST[standard(d)])
        if isinstance(d, FnDecl) and standard(d) in ("net.receive", "net.send"):
            it.provide(d.name, getattr(it, standard(d)[4:]))
    try:
        if fn == "main" and not args:
            return it.call(fn, args)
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
