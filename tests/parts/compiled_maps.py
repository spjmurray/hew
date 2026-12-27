"""Maps both ways, what the backend refuses, and a short fuzz."""
import os
import subprocess
import tempfile

from common import case
from programs import MAPS_RUN
import fuzzc
import hewc
import hewmod
import hewrun
from hewrun import Interp

with tempfile.TemporaryDirectory() as _t:
    # Maps, compiled and interpreted: held in each other and in lists, copied,
    # changed in place, and with keys that make a `map` change its hash.
    _p = os.path.join(_t, "maps.hew")
    with open(_p, "w") as _o:
        _o.write(MAPS_RUN)
    for _fn, _argss in (("f", ([4], [5], [9])), ("g", ([],)),
                        ("h", ([4], [40])),
                        ("names", ([10], [333])), ("nest", ([4],)),
                        ("alike", ([4, 4], [4, 5])), ("high", ([10], [200])),
                        ("plan", ([10], [400])), ("diary", ([4],)),
                        ("order", ([-1, 5, -1, 5], [-1, 5, 1, 2],
                                   [3, 5, 3, 4])),
                        ("hashed", ([0, 77, -5, 3, 1023],
                                    [99, 2**64 - 1, -5, 200, 2**32 - 1])),
                        ("far", ([40, 1], [400, 1048576], [400, 4294967296]))):
        _d, _c = hewmod.program(_p)
        assert not _c.errors, _c.errors
        _src, _b = os.path.join(_t, "maps.c"), os.path.join(_t, "maps")
        with open(_src, "w") as _o:
            _o.write(hewc.emit(_d, _c, _p, _fn))
        _g = subprocess.run([*hewc.CC, "-fsanitize=address,undefined", _src,
                             "-o", _b], text=True, capture_output=True)
        assert _g.returncode == 0, _g.stderr
        for _a in _argss:
            _g = subprocess.run([_b, *map(str, _a)], text=True,
                                capture_output=True)
            _want = repr(Interp(_d, _p).call(_fn, list(_a)))
            case(f"maps, compiled and interpreted, agree: {_fn}{tuple(_a)}",
                 _g.stdout.split(" = ", 1)[-1].strip() == _want and not _g.stderr,
                 (_g.stdout + _g.stderr)[:300] + " | " + _want[:200])

    # The hash is written twice, once for each way to run.
    _p = os.path.join(_t, "scatter.hew")
    with open(_p, "w") as _o:
        _o.write("fn f(s: u64, k: u64, m: u32) -> u32 uses { } "
                 "{ scatter(s, k, m) }")
    hewc.build(_p, "f", _b := os.path.join(_t, "scatter"))
    _diff = []
    for _a in ((s, k, m) for s in (0, 1, 2**64 - 1, 11400714819323198485)
               for k in (0, 1, 128, 2**32 - 1, 2**32, 2**63 + 12345, 2**64 - 1)
               for m in (0, 6, 1023, 2**32 - 1)):
        _g = subprocess.run([_b, *map(str, _a)], text=True, capture_output=True)
        if _g.stdout.split(" = ")[-1].strip() != str(hewrun.scatter(*_a)):
            _diff.append((_a, _g.stdout))
    case("scatter, compiled and interpreted, is one hash", not _diff,
         f"{_diff[:2]}")

    for _label, _frag, _src in [
        ("an unproved program", "not proved",
         "fn f(n: u32) -> u32 uses { } { n + 1 }"),
        ("recursion whose measure does not fall", "recursive measure falls",
         "fn f(n: u32) -> u32 decreases n uses { clock.deadline } "
         "{ if n == 0 { 0 } else { f(n) } }"),
        ("comparing sums", "`==` on S and S",
         "type S = | A | B(u32) fn f(n: u32) -> bool uses { } { B(n) == A }"),
        ("a record inside itself with no sum between", "no sum type between",
         "type R = { kids: list<R>, v: u32 } fn f(n: u32) -> R uses { } "
         "{ let e: list<R> = []; R { kids: e, v: n } }"),
        ("a type with no finite value", "no finite value",
         "type T = | N(T, T) fn f(n: u32) -> u32 uses { } { n }"),
        ("a host function", "no body",
         "fn h() -> u32 fn f(n: u32) -> u32 uses { } { h() }"),
        ("a function that can fail", "can fail",
         "fn f(n: u32) -> u32 uses { } fails { Z when n == 0 } "
         "{ if n == 0 { raise Z } else { n } }"),
    ]:
        _p = os.path.join(_t, "r.hew")
        with open(_p, "w") as _f:
            _f.write(_src)
        try:
            hewc.compile_c(_p, "f")
            case(f"the backend refuses {_label}", False, "accepted")
        except hewc.Refused as e:
            case(f"the backend refuses {_label}", _frag in str(e), str(e))


_tally, _bad = fuzzc.fuzz(30, "suite")
case("compiled and interpreted programs agree",
     not _bad and _tally.get("agree", 0) >= 10,
     f"{_tally} {_bad[0][2] if _bad else ''}")
