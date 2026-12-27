"""What every part of the suite shares: `case`, loading and calling a program.

Importing it makes the process ready to prove. `tests/run_tests.py` starts
each part in one of its own.
"""
import atexit
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
sys.path.insert(0, os.path.join(ROOT, "tests"))

# What is proved here is proved here: nobody's kept proofs, and none left.
os.environ["XDG_CACHE_HOME"] = tempfile.mkdtemp()
atexit.register(shutil.rmtree, os.environ["XDG_CACHE_HOME"], True)

import hewc                                                        # noqa: E402
from hewast import ParseError, parse                               # noqa: E402
from hewrun import Checker, HewError, Raised, Interrupted          # noqa: E402

VERBOSE = "-v" in sys.argv
DUKE = os.path.join(ROOT, "examples", "duke")
# Where the runner reads how it goes, a line a case.
_TO = os.environ.pop("HEW_SUITE_RESULTS", None)
_report = open(_TO, "a", encoding="utf-8") if _TO else None


def case(label, ok, detail=""):
    if _report:
        _report.write(json.dumps([label, bool(ok), "" if ok else str(detail)]) + "\n")
        _report.flush()
    if VERBOSE or not ok:
        print(f"  {'PASS' if ok else 'FAIL'}  {label}" + (f"\n        {detail}" if detail and not ok else ""))


def have_z3():
    try:
        import z3                                                  # noqa: F401
        return True
    except ImportError:
        case("z3 available (pip install z3-solver)", False, "skipping proofs")
        return False


def deep_stack():
    """The headroom that `recurse.hew` gave everything after it."""
    sys.setrecursionlimit(100_000)


def ex(name):
    return os.path.join(ROOT, "examples", name)


def load(name):
    p = ex(name)
    decls = parse(open(p, encoding="utf-8").read(), p)
    return decls, Checker(decls, p).check(), p


def acc_mix(lo, hi):
    a = 0
    for i in range(lo, hi + 1):
        a = (a + i) % 1000003
    return a


def expect_static(name, fragments):
    """Exactly these static errors, in any order. Each entry is a substring,
       or a tuple of substrings that must all appear in the same error."""
    _, errs, _ = load(name)
    case(f"{name}: {len(fragments)} static error(s)", len(errs) == len(fragments),
         f"got {len(errs)}: {errs}")
    for frag in fragments:
        parts = frag if isinstance(frag, tuple) else (frag,)
        case(f"{name}: error mentions {' + '.join(parts)!r}",
             any(all(p in e for p in parts) for e in errs),
             f"errors were: {errs}")


def parse_fails(src, frag):
    try:
        parse(src, "<p>")
        return False
    except ParseError as e:
        return frag in str(e)


def call(interp, fn, args):
    try:
        return ("ok", interp.call(fn, args))
    except Raised as r:
        return ("raised", r.variant)
    except Interrupted as e:
        return ("interrupted", str(e))
    except HewError as e:
        return ("error", str(e))


def compiled(d, c, path, entry, out):
    """Compile without asking again whether it is proved."""
    subprocess.run(hewc.CC + ["-x", "c", "-", "-o", out], check=True,
                   input=hewc.emit(d, c, path, entry), text=True)
