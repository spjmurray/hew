"""`ordered`: against a sorted list, and broken so as not to prove."""
import os
import subprocess
import tempfile

from common import ROOT, case
import hewc
import hewmod
import hewvc

with tempfile.TemporaryDirectory() as _t:
    # What an `ordered` is compiled to, against a sorted list.
    import bisect as _bis                                            # noqa: E402
    _map, _core = (os.path.join(ROOT, *d) for d in (("rigs", "map"), ("core",)))
    _b = os.path.join(_t, "replay")
    hewc.build(os.path.join(_map, "replay.hew"), "main", _b)

    def _replayed(steps, span):
        ks, vs, r, h = [], {}, 1, 0
        for k in range(steps):
            r = (r * 1103515245 + 12345) % 2**31
            kind = r // 65536 % 8
            r = (r * 1103515245 + 12345) % 2**31
            key = k % span if k // 1024 % 4 == 0 else r // 256 % span
            i = _bis.bisect_left(ks, key)
            held = i < len(ks) and ks[i] == key
            if kind < (4 if k // 4096 % 2 == 0 else 1):
                if not held:
                    ks.insert(i, key)
                vs[key] = k
            elif kind < 5:
                if held:
                    del ks[i]
            else:
                j = i + held
                for x in (vs[key] if held else 7,
                          ks[j] if j < len(ks) else 8, ks[i - 1] if i else 9,
                          len(ks)):
                    h = (h * 31 + x) % 1000000007
        return "".join(f"{x}\n" for x in [h, *ks])

    for _steps, _span in ((0, 1), (500, 3), (9000, 200), (30000, 5000),
                          (200000, 1000000)):
        _g = subprocess.run([_b], input=f"{_steps} {_span}\n", text=True,
                            capture_output=True)
        case(f"an ordered map, {_steps} steps over {_span} keys: as a Python model",
             _g.returncode == 0 and _g.stdout == _replayed(_steps, _span),
             _g.stdout[:60] + _g.stderr)
    for _why, _a, _z, _fn in (
            ("loses an item in a split", "from[half].k, n - half);",
             "from[half].k, n - half - 1);", "split"),
            ("forgets a new least key",
             "    dir[d].lo = if i == 0 { key } else { dir[d].lo };\n", "",
             "put_in"),
            ("splits a block and puts the key where it would have gone",
             "        i = rank(pool[dir[d].b].at, dir[d].n, key);\n", "",
             "put_new"),
            ("reuses a block in use", "    dir[d].b = b;\n    dir[d].n = n;\n",
             "    dir[d].n = n;\n", "enter"),
            ("in one arm of an `if`, builds no block",
             "{ more(dir, nd, pool, p, q, w) }", "{ true }", "grow"),
            ("in one arm of an `if`, keeps the old value",
             "        set_in(dir, nd, pool, s.d, s.i, val, q, w);\n", "",
             "set_key"),
            ("in one arm of an `if`, does not count a new key",
             "Size { nd: p.nd, n: n + 1 }", "Size { nd: p.nd, n: n }",
             "set_key")):
        _s = open(os.path.join(_core, "ordered.hew")).read()
        assert _s.count(_a) == 1, _why
        _p = os.path.join(_t, "broken_ordered.hew")
        with open(_p, "w") as _o:
            _o.write(_s.replace(_a, _z))
        _, _c = hewmod.program(_p)
        _v = hewvc.verify(_c, only={_fn}, written=False)
        case(f"an ordered map that {_why} does not prove",
             bool(_v) and any(o.result.kind != "PROVED" for o in _v))
