"""Compiled containers against models: lru and the exchange."""
import os
import subprocess
import sys
import tempfile

from common import ROOT, case
import hewc
import hewvc

with tempfile.TemporaryDirectory() as _t:
    # The cache, against a few lines of Python that cannot be wrong the same way.
    from collections import OrderedDict as _OD
    _b = os.path.join(_t, "lru")
    hewc.build(os.path.join(ROOT, "benchmarks", "lru", "lru.hew"), "main", _b)
    for _size, _n in ((1, 50), (2, 999), (77, 7777), (1000, 30000)):
        _m, _r, _hit = _OD(), [0, 1], 0
        for _ in range(_n):
            _k = []
            for _i in (0, 1):
                _r[_i] = (_r[_i] * 1103515245 + 12345) % 2**31
                _k.append(_r[_i] % (10 * _size))
            if _k[0] in _m:
                del _m[_k[0]]
            elif len(_m) == _size:
                _m.popitem(last=False)
            _m[_k[0]] = True
            if _k[1] in _m:
                _m.move_to_end(_k[1])
                _hit += 1
        _g = subprocess.run([_b], input=f"{_size} {_n}\n", text=True,
                            capture_output=True)
        case(f"lru, {_size} entries: the same hits as a Python model",
             _g.stdout == f"{_hit}\n{_n - _hit}\n", _g.stdout + _g.stderr)
    # The exchange, against its models. The rivals' tests are too big for here.
    for _name, _src, _dir, _cases in (
            ("exchange", "hew-2", "", "right-mixed-3 right-checks "
             "right-amend-full hard-largest-value hard-bad-later 3"),
            ("exchange, changed", "hew-changed", "change", "changed-mixed-3 "
             "changed-thin changed-queue changed-amend-ice changed-kill 5")):
        _x = os.path.join(ROOT, "benchmarks", "exchange")
        _b = os.path.join(_t, _src)
        hewc.build(os.path.join(_x, "entries", _src, "engine.hew"), "main", _b)
        _d = os.path.join(_t, "in_" + _src)
        subprocess.run([sys.executable, os.path.join(_x, _dir, "cases.py"), _d,
                        *_cases.split()], check=True)
        for _c in _cases.split():
            with open(os.path.join(_d, _c + ".in"), "rb") as _f:
                _in = _f.read()
            _g = subprocess.run([_b], input=_in, capture_output=True)
            _m = subprocess.run([sys.executable, os.path.join(
                _x, _dir, "model.py")], input=_in, capture_output=True)
            case(f"{_name}, {_c}: what the model says", _m.returncode == 0
                 and _g.returncode == 0 and _g.stdout == _m.stdout,
                 str(_g.stdout[-200:]) + str(_g.stderr))
    # Each of these is a cache that is wrong, and must not prove.
    import shutil                                                    # noqa: E402
    for _why, _f, _a, _z, _fn in (
            ("evicts the newest", "cache", "let i = first(o);\n    rekey",
             "let i = o.links[0].prev;\n    rekey", "evict"),
            ("forgets a link back", "order", "    o.links[q].prev = p;\n", "",
             "unlink"),
            ("stops a lookup one short", "table", "while p < n && found == 0",
             "while p + 1 < n && found == 0", "scan")):
        _d = os.path.join(_t, "m_" + _f)
        os.makedirs(_d)
        for _x in ("order", "table", "cache"):
            shutil.copy(os.path.join(ROOT, "benchmarks", "lru", _x + ".hew"), _d)
        _p = os.path.join(_d, _f + ".hew")
        _s = open(_p).read()
        assert _s.count(_a) == 1, _why
        with open(_p, "w") as _o:
            _o.write(_s.replace(_a, _z))
        import hewmod as _hm                                         # noqa: E402
        _, _c = _hm.program(_p)
        _v = hewvc.verify(_c, only={_fn}, written=False)
        case(f"a cache that {_why} does not prove",
             any(o.result.kind != "PROVED" for o in _v))
