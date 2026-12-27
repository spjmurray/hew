"""The VACID-0 sparse array and heap."""
import os
import re
import subprocess
import tempfile

from common import ROOT, case, compiled, deep_stack
import hewc
import hewvc
from hewrun import HewError, Interp, Record

deep_stack()          # as it was when these ran after recurse.hew
# The sparse array of VACID-0: proved, refuted when broken, and run.
import random                                                        # noqa: E402

VACID = os.path.join(ROOT, "benchmarks", "vacid")
SPARSE = os.path.join(VACID, "sparse.hew")
REPLAY = os.path.join(VACID, "replay.hew")


def replayed(n, ops):
    """What `replay` must return, by a dictionary with default 0."""
    a, reads = {}, []
    for op in ops:
        i, w = op // 2 % n, op // 65536 % 1000
        if op % 2:
            a[i] = w if w < 500 else 500 - w
        else:
            reads.append(a.get(i, 0))

    def ints(xs):
        return "[" + ", ".join(f"Int {{v: {x}}}" for x in xs) + "]"
    return (f"Out {{reads: {ints(reads)}, "
            f"last: {ints(a.get(i, 0) for i in range(n))}}}",
            len(a) == n)


for _path, _least, _most in ((SPARSE, 150, 1_700_000),
                             (REPLAY, 150, 3_000_000)):
    _obs = hewvc.verify(hewc.program(_path)[1])
    _name = os.path.basename(_path)
    _bad = [(o.owner, o.kind, o.result.kind) for o in _obs
            if o.result.kind != "PROVED"]
    case(f"{_name}: every obligation is proved", not _bad, f"{_bad}")
    case(f"{_name}: and there are enough of them", len(_obs) >= _least,
         f"{len(_obs)} obligations")
    _spent = sum(max(o.result.cost, 0) for o in _obs)
    case(f"{_name}: and cheaply", _spent < _most, f"{_spent} steps")

with tempfile.TemporaryDirectory() as _t:
    _b = os.path.join(_t, "h")
    hewc.build(SPARSE, "harness", _b)
    _g = subprocess.run([_b, "5"], text=True, capture_output=True)
    case("sparse array: the paper's harness holds, compiled",
         _g.stdout == "harness(5) = True\n", _g.stdout + _g.stderr)

    # `put` broken three ways: each refuted, and each trapping when run.
    _src = open(SPARSE, encoding="utf-8").read()
    _write = "            s.back[s.n].p = i;\n"
    _broken = os.path.join(_t, "sparse.hew")
    for _label, _old, _new in (
            ("skips a write", _write, ""),
            ("writes the wrong index", _write, "            s.back[i].p = i;\n"),
            ("forgets n", "            s.n = s.n + 1;\n", "")):
        case(f"sparse array: the text to break, to make `put` that {_label}, "
             "occurs once", _src.count(_old) == 1, str(_src.count(_old)))
        with open(_broken, "w") as _f:
            _f.write(_src.replace(_old, _new))
        _d, _c = hewc.program(_broken)
        _kinds = [o.result.kind for o in hewvc.verify(_c, {"put"})]
        case(f"sparse array: `put` that {_label} is refuted",
             "REFUTED" in _kinds, f"{_kinds}")
        try:
            _r = Interp(_d, _broken).call("harness", [9])
            case(f"sparse array: `put` that {_label} traps", False, f"{_r}")
        except HewError:
            case(f"sparse array: `put` that {_label} traps", True)
    try:
        hewc.compile_c(_broken, "harness")
        case("sparse array: a broken one is not compiled", False, "accepted")
    except hewc.Refused as e:
        case("sparse array: a broken one is not compiled",
             "not proved" in str(e), str(e))

    # That there is always room rests on `full`, and on nothing else.
    case("sparse array: the lemma is used once",
         _src.count("            full(s, i)\n") == 1)
    with open(_broken, "w") as _f:
        _f.write(_src.replace("            full(s, i)\n", "            true\n"))
    _kinds = [o.result.kind for o in hewvc.verify(
        hewc.program(_broken)[1], {"put"})]
    case("sparse array: without the counting argument `put` does not prove",
         any(k != "PROVED" for k in _kinds), f"{_kinds}")

    # Compiled, against the model, on arrays of junk.
    _b = os.path.join(_t, "replay")
    hewc.build(REPLAY, "replay", _b)
    _r = random.Random(2010)
    _runs = [(n, _r.randrange(2 ** 32),
              [_r.randrange(2 ** 32) for _ in range(600)])
             for n in (1, 2, 7, 32, 100) for _ in range(3)]

    def _differs(exe):
        bad = []
        for n, seed, ops in _runs:
            g = subprocess.run([exe, str(n), str(seed), str(ops)], text=True,
                               capture_output=True)
            want = replayed(n, ops)[0]
            if g.returncode or g.stdout.partition(" = ")[2] != want + "\n":
                bad.append((n, seed))
        return bad
    _wrong = _differs(_b)
    case("sparse array: compiled as the model",
         not _wrong, f"(n, seed): {_wrong}")
    case("sparse array: and some of those runs fill the array",
         any(replayed(n, ops)[1] for n, _, ops in _runs))
    _n, _seed, _ops = 3, 1, _runs[0][2][:40]
    _d, _ = hewc.program(REPLAY)
    _got = str(Interp(_d, REPLAY).call("replay", [_n, _seed, list(_ops)]))
    case("sparse array: interpreted as the model",
         _got == replayed(_n, _ops)[0], _got)

    # The comparison can fail: a broken `put`, compiled without its proof.
    with open(_broken, "w") as _f:
        _f.write(_src.replace(_write, "            s.back[i].p = i;\n"))
    _p = os.path.join(_t, "replay.hew")
    with open(_p, "w") as _f:
        _f.write(open(REPLAY, encoding="utf-8").read())
    _d, _c = hewc.program(_p)
    _x = os.path.join(_t, "wrong")
    subprocess.run(hewc.CC + ["-x", "c", "-", "-o", _x], check=True,
                   input=hewc.emit(_d, _c, _p, "replay"), text=True)
    case("sparse array: the comparison catches a broken `put`", _differs(_x))

# The heap of VACID-0, and the sort: the same again. That the output holds the
# input's items is claimed apart from its being in order, and tested apart.
HEAP = os.path.join(VACID, "heap.hew")
HEAPSORT = os.path.join(VACID, "heapsort.hew")

# heapsort.hew uses heap.hew, so this is every obligation in both, once.
_hd, _hc = hewc.program(HEAPSORT)
_obs = hewvc.verify(_hc)
_bad = [(o.owner, o.kind, o.result.kind) for o in _obs
        if o.result.kind != "PROVED"]
case("heap: every obligation is proved", not _bad, f"{_bad}")
case("heap: and there are enough of them", len(_obs) >= 600,
     f"{len(_obs)} obligations")
_spent = sum(max(o.result.cost, 0) for o in _obs)
case("heap: and cheaply", _spent < 25_000_000, f"{_spent} steps")
_top = max(o.result.cost for o in _obs)
case("heap: and none is near the limit", _top < hewvc.RLIMIT // 4,
     f"{_top} steps")


with tempfile.TemporaryDirectory() as _t:
    _d, _c = hewc.program(HEAP)
    case("heap: nothing in it is trusted",
         not [f for f in _c.fns.values() if f.body is None])
    _b = os.path.join(_t, "h")
    compiled(_d, _c, HEAP, "harness", _b)
    _g = subprocess.run([_b], text=True, capture_output=True)
    case("heap: the paper's harness holds, compiled",
         _g.stdout == "harness() = True\n", _g.stdout + _g.stderr)

    _src = open(HEAP, encoding="utf-8").read()
    _broken = os.path.join(_t, "heap.hew")
    _arr = [5, 3, 9, 3, 8, 1, 7, 2]

    def _break(old, new, what, only):
        """The program with that change, and what does not prove of the
           functions it could matter to: the rest see contracts."""
        case(f"heap: the text to break, to {what}, occurs once",
             _src.count(old) == 1, str(_src.count(old)))
        with open(_broken, "w") as f:
            f.write(_src.replace(old, new))
        d, c = hewc.program(_broken)
        return d, c, {(o.owner, o.kind, o.result.kind)
                      for o in hewvc.verify(c, only)
                      if o.result.kind != "PROVED"}

    def _traps(d):
        try:
            Interp(d, _broken).call(
                "heap_sort", [[Record("Int", {"v": v}) for v in _arr]])
            return False
        except HewError:
            return True

    _zero = ("    h.cells[c].v = v;\n", "    h.cells[c].v = 0;\n")
    _contract = "body satisfies its contract"
    for _what, _owner, _old, _new in (
            ("lose the values, and sort to all zeros", "put", *_zero),
            ("sink past the greater child", "below",
             "h.cells[l + 1].v < h.cells[l].v",
             "h.cells[l + 1].v > h.cells[l].v"),
            ("stop rising below the root", "insert",
             "while hole > 1 && e < h.cells[hole / 2].v",
             "while hole > 1 && e < h.cells[hole / 2].v && hole > 3")):
        _d, _c, _bad = _break(_old, _new, _what, {_owner})
        case(f"heap: to {_what} is refuted, in `{_owner}`",
             _bad == {(_owner, _contract, "REFUTED")}, f"{_bad}")
        case(f"heap: to {_what} traps", _traps(_d))
    try:
        hewc.compile_c(_broken, "harness")
        case("heap: a broken one is not compiled", False, "accepted")
    except hewc.Refused as e:
        case("heap: a broken one is not compiled", "not proved" in str(e),
             str(e))

    # In order is not enough. A sort that writes one item twice, and so
    # drops another, is caught though what it leaves is in order; the solver
    # finds no counterexample, but it does not pass.
    _d, _c, _bad = _break(
        "        arr[i].v = x.v;\n",
        "        arr[i].v = if i == 1 { arr[0].v } else { x.v };\n",
        "write an item twice", {"heap_sort"})
    case("heap: a sort that writes an item twice does not prove", bool(_bad))
    case("heap: a sort that writes an item twice traps", _traps(_d))
    # And the harness needs to be told that the items are the same ones.
    _d, _c, _bad = _break(
        "             same_items(old(arr), arr, result)\n",
        "             len(arr) == old(len(arr))\n",
        "promise order alone", {"heap_sort", "harness"})
    case("heap: without the same items, the paper's harness is refuted",
         _bad == {("harness", _contract, "REFUTED")}, f"{_bad}")

    # Compiled, against Python's sort: the values, and the pairing itself.
    def _sorts(exe):
        """The inputs it gets wrong, and whether any output was disordered."""
        r, bad, tangled = random.Random(2010), [], False
        for n in (0, 1, 2, 3, 8, 31, 200, 1000):
            for top in (2, n + 1, 2 ** 31 - 1):
                xs = [r.randint(-top - (top > 2 ** 30), top)
                      for _ in range(n)]
                g = subprocess.run([exe, str(xs)], text=True,
                                   capture_output=True)
                now, sep, how = g.stdout.partition(" = ")[2].partition("how:")
                frm, _, to = how.partition("to:")
                now, frm, to = ([int(x) for x in re.findall(
                    r": (-?\d+)}", part)] for part in (now, frm, to))
                tangled |= now != sorted(now)
                if g.returncode or not sep or now != sorted(xs) \
                        or sorted(frm) != list(range(n)) \
                        or [xs[j] for j in frm] != now \
                        or [frm[i] for i in to] != list(range(n)):
                    bad.append(n)
        return bad, tangled
    _b = os.path.join(_t, "sorted")
    compiled(_hd, _hc, HEAPSORT, "sorted", _b)
    _wrong, _ = _sorts(_b)
    case("heap: compiled as Python sorts, and paired as it says", not _wrong,
         f"{_wrong}")
    # The comparison can fail, and on items alone: compiled without its
    # proof, the one that loses the values is in order every time.
    _break(*_zero, "lose the values again", {"put"})
    _p = os.path.join(_t, "heapsort.hew")
    with open(_p, "w") as _f:
        _f.write(open(HEAPSORT, encoding="utf-8").read())
    _d, _c = hewc.program(_p)
    _x = os.path.join(_t, "wrong")
    compiled(_d, _c, _p, "sorted", _x)
    _wrong, _tangled = _sorts(_x)
    case("heap: the comparison catches wrong items that are in order",
         bool(_wrong) and not _tangled, f"{_wrong} {_tangled}")
