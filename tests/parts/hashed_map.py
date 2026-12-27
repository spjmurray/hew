"""`map`: against a dict, other keys, and broken so as not to prove."""
import os
import subprocess
import tempfile

from common import ROOT, case
import hewc
import hewmod
import hewvc

with tempfile.TemporaryDirectory() as _t:
    _map, _core = (os.path.join(ROOT, *d) for d in (("rigs", "map"), ("core",)))
    # And what a `map` is, against a dict and the slots its keys are in.
    _b = os.path.join(_t, "replay_hashed")
    hewc.build(os.path.join(_map, "replay_hashed.hew"), "main", _b)

    def _rehashed(steps, span, stride):
        ks, vs, r, h = [], {}, 1, 0
        at = {}
        for k in range(steps):
            r = (r * 1103515245 + 12345) % 2**31
            kind = r // 65536 % 8
            r = (r * 1103515245 + 12345) % 2**31
            key = stride * (k % span if k // 1024 % 4 == 0 else r // 256 % span)
            if kind < (4 if k // 4096 % 2 == 0 else 1):
                if key not in at:
                    at[key] = len(ks)
                    ks.append(key)
                vs[key] = k
            elif kind < 5:
                if key in at:
                    i, last = at.pop(key), ks.pop()
                    if last != key:
                        ks[i], at[last] = last, i
            else:
                for x in (vs[key] if key in at else 7, len(ks)):
                    h = (h * 31 + x) % 1000000007
        return [h, *ks]

    for _steps, _span, _stride, _changes in (
            (0, 1, 1, 0), (500, 3, 1, 0), (30000, 5000, 1, 0),
            (30000, 5000, 1048576, 1), (200000, 1000000, 1, 0),
            (200000, 1000000, 65536, 1)):
        _g = subprocess.run([_b], input=f"{_steps} {_span} {_stride}\n",
                            text=True, capture_output=True)
        _got = [int(x) for x in _g.stdout.split()]
        case(f"a map, {_steps} steps over {_span} keys {_stride} apart: as a "
             "Python model", _g.returncode == 0
             and _got[:1] + _got[2:] == _rehashed(_steps, _span, _stride),
             _g.stdout[:60] + _g.stderr)
        case(f"and its hash {'changes' if _changes else 'does not change'}",
             _got[1:2] == [_changes], f"{_got[:2]}")
    # Nor does the proof of either know what a key is: the other sorts do.
    for _n, _all, _what, _id in (
            (_n, _all, *_x) for _n, _all in (("hashed", 600), ("ordered", 1400))
            for _x in (("a record", "{ a: u64, b: i64, n: u32 }"),
                       ("a u32", "u32"))):
        _s = open(os.path.join(_core, _n + ".hew")).read()
        assert _s.count("type Id    = u64") == 1
        _p = os.path.join(_t, f"other_{_n}.hew")
        with open(_p, "w") as _o:
            _o.write(_s.replace("type Id    = u64", "type Id    = " + _id))
        _, _c = hewmod.program(_p)
        _v = hewvc.verify(_c)          # as `check` asks: the quick way gives up
        case(f"{_n}.hew proves with {_what} for a key, all of it",
             len(_v) > _all and all(o.result.kind == "PROVED" for o in _v))
    for _why, _a, _z, _fn in (
            ("changes its hash and leaves its entries",
             "        rehash(es, hs, i, len(hs), fresh)\n", "        true\n",
             "insert"),
            ("in one arm of an `if`, puts a key and does not count it",
             "key, val, fresh, q, w)\n    }", "key, val, fresh, q, w);\n"
             "        n\n    }", "set_key"),
            ("deletes a key and keeps its value", "    vs[i].v = vs[n].v;\n",
             "", "take"),
            ("stops a lookup early", "while i != 0 && es[i].key != key",
             "while i > 1 && es[i].key != key", "seek")):
        _s = open(os.path.join(_core, "hashed.hew")).read()
        assert _s.count(_a) == 1, _why
        _p = os.path.join(_t, "broken_hashed.hew")
        with open(_p, "w") as _o:
            _o.write(_s.replace(_a, _z))
        _, _c = hewmod.program(_p)
        _v = hewvc.verify(_c, only={_fn}, written=False)
        case(f"a map that {_why} does not prove",
             bool(_v) and any(o.result.kind != "PROVED" for o in _v))
