"""The LRAT checker, and the solver that checks its own proofs."""
import os
import random
import shutil
import subprocess
import tempfile

from common import ROOT, case, compiled, deep_stack
import hewast
import hewc
import hewrun
import hewvc
from hewast import parse
from hewrun import Interp, Record

deep_stack()          # as it was when these ran after recurse.hew
# The LRAT checker. That it is right is proved, about any assignment. That
# the assignment is any at all rests on no code reading it, which is not
# something hew can state, so it is settled here from the syntax tree.
LRAT = os.path.join(ROOT, "benchmarks", "lrat", "lrat.hew")


def read_by_code(decls, ghost="a", of="Flag"):
    """Where the body of a function does anything with its ghost parameter
       but hand it to another function as that one's ghost."""
    fns = {f.name: f for f in decls if isinstance(f, hewast.FnDecl)}
    place = {n: i for n, f in fns.items() if f.kind == "fn"
             for i, p in enumerate(f.params)
             if p.name == ghost and of in str(p.ty)}

    def visit(n):
        if isinstance(n, hewast.While):
            return visit(n.cond) + visit(n.body)
        if isinstance(n, hewast.Name):
            return [n] if n.id == ghost else []
        out = []
        for c in hewrun.children(n):
            if isinstance(n, hewast.Call) and isinstance(n.fn, hewast.Name) \
                    and n.fn.id in place and isinstance(c, hewast.Name) \
                    and c is n.args[place[n.fn.id]]:
                continue
            out += visit(c)
        return out
    return place, [(n, x.line) for n in place for x in visit(fns[n].body)]


def tree_proof(clauses, nvars):
    """An LRAT proof by splitting on every variable in turn, or None if some
       assignment satisfies the clauses."""
    steps, free = [], [len(clauses) + 1]

    def go(lits):
        for i, c in enumerate(clauses):
            if all(-x in lits for x in c):
                return i + 1
        if len(lits) == nvars:
            return None
        kids = [go(lits + [s * (len(lits) + 1)]) for s in (1, -1)]
        if None in kids:
            return None
        me, free[0] = free[0], free[0] + 1
        steps.append([me, [-x for x in lits], kids])
        return me
    return None if go([]) is None else steps


def lrat_text(steps):
    return "".join(f"{i} {''.join(f'{x} ' for x in c)}0 "
                   f"{''.join(f'{h} ' for h in hs)}0\n" for i, c, hs in steps)


def cnf_text(nvars, clauses):
    return f"p cnf {nvars} {len(clauses)}\n" + "".join(
        "".join(f"{x} " for x in c) + "0\n" for c in clauses)


def lrat_says(exe, cnf, proof, size=None):
    g = subprocess.run([exe], text=True, capture_output=True,
                       input=f"{len(cnf) if size is None else size}\n{cnf}"
                             f"{proof}")
    said = g.stdout.rstrip("\n")
    return said if g.returncode == (said != "VERIFIED") else \
        f"{said!r}, exit {g.returncode}"


def solvable(nvars, clauses):
    return any(all(any((x > 0) == bool(m >> abs(x) - 1 & 1) for x in c)
                   for c in clauses) for m in range(2 ** nvars))


_ld, _lc = hewc.program(LRAT)
_obs = hewvc.verify(_lc)
_bad = [(o.owner, o.kind, o.result.kind) for o in _obs
        if o.result.kind != "PROVED"]
case("lrat: every obligation is proved", not _bad, f"{_bad}")
case("lrat: and there are enough of them", len(_obs) >= 460,
     f"{len(_obs)} obligations")
_spent = sum(max(o.result.cost, 0) for o in _obs)
case("lrat: and cheaply", _spent < 25_000_000, f"{_spent} steps")
_top = max(o.result.cost for o in _obs)
case("lrat: and none is near the limit", _top < hewvc.RLIMIT // 3,
     f"{_top} steps")
case("lrat: nothing is trusted but reading and writing",
     {f.name for f in _lc.fns.values() if f.body is None}
     == {"read", "write"})
_place, _reads = read_by_code(parse(open(LRAT, encoding="utf-8").read(), LRAT))
case("lrat: the assignment goes to `check`, and on to what it calls",
     set(_place) == {"check", "hints", "step"}, f"{_place}")
case("lrat: and no code reads it", not _reads, f"{_reads}")

with tempfile.TemporaryDirectory() as _t:
    _src = open(LRAT, encoding="utf-8").read()
    _broken = os.path.join(_t, "lrat.hew")
    for _what, _old, _new in (
            ("its length is taken", "    let now: u32 = 0;\n",
             "    let now: u32 = len(a);\n"),
            ("a fact is asked in code", "    let now: u32 = 0;\n",
             "    let now: u32 = if holds(a, 0) { 1 } else { 0 };\n"),
            ("it is bound to another name", "    let now: u32 = 0;\n",
             "    let now: u32 = 0;\n    let b = a;\n")):
        assert _src.count(_old) == 1
        _, _reads = read_by_code(parse(_src.replace(_old, _new), LRAT))
        case(f"lrat: that no code reads it can fail: {_what}",
             [n for n, _ in _reads] == ["check"], f"{_reads}")

    # Checkers that accept too much. None may prove.
    _any = ("why = if found { fine() } else { no_conflict() };",
            "why = fine();")
    for _what, _owner, _old, _new in (
            ("needs no conflict", "hints", *_any),
            ("takes a RAT step on trust", "hints", "why = rat_step();",
             "why = fine();"),
            ("marks the literal and not its negation", "step",
             "mark[neg(u)].v = now", "mark[u].v = now"),
            ("overlooks a second literal", "unit", "{ l } else { stuck() }",
             "{ l } else { u }"),
            ("keeps the marks of the last clause", "check",
             "now = now + 1;", "now = max(now, 1);"),
            ("stops at any clause", "check", "if from == to {",
             "if from <= to {")):
        case(f"lrat: the text to break, so that it {_what}, occurs once",
             _src.count(_old) == 1, str(_src.count(_old)))
        with open(_broken, "w") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = [o.result.kind for o in hewvc.verify(
            hewc.program(_broken)[1], {_owner})]
        case(f"lrat: one that {_what} is refuted", "REFUTED" in _kinds,
             f"{set(_kinds)}")

    _exe = os.path.join(_t, "lrat")
    compiled(_ld, _lc, LRAT, "main", _exe)
    with open(_broken, "w") as _f:
        _f.write(_src.replace(*_any))
    _wrong = os.path.join(_t, "wrong")
    compiled(*hewc.program(_broken), _broken, "main", _wrong)

    _four = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"
    _two, _end = "5 2 0 1 2 0\n", "6 0 5 3 4 0\n"
    for _what, _cnf, _proof, _want in (
            ("a proof", _four, _two + _end, "VERIFIED"),
            ("one that deletes what is done with", _four,
             _two + "5 d 1 2 0\n" + _end, "VERIFIED"),
            ("one whose numbers skip", _four, _two + "90 0 5 3 4 0\n",
             "VERIFIED"),
            ("one with more hints than it needs", _four,
             _two + "6 0 5 3 4 1 0\n", "VERIFIED"),
            ("an empty clause in the CNF", "p cnf 1 1\n0\n", "2 0 1 0\n",
             "VERIFIED"),
            ("comments, and a clause over two lines",
             "c x\n" + _four.replace("1 2 0", "1\n2 0", 1) + "%\n0\n",
             _two + _end, "VERIFIED"),
            ("a wrong hint", _four, "5 2 0 1 3 0\n" + _end,
             "step 5: hint not unit"),
            ("a dropped hint", _four, "5 2 0 1 0\n" + _end,
             "step 5: no conflict"),
            ("a dropped step", _four, _end, "step 6: missing clause"),
            ("a clause deleted too soon", _four, _two + "5 d 3 0\n" + _end,
             "step 6: missing clause"),
            ("a deletion of nothing", _four, _two + "5 d 7 0\n" + _end,
             "step 5: missing clause"),
            ("a clause that uses itself", _four, "5 2 0 5 0\n",
             "step 5: missing clause"),
            ("a number used twice", _four, _two + "5 0 5 3 4 0\n",
             "step 5: bad clause number"),
            ("a RAT step", _four, "5 2 0 -3 1 0\n" + _end,
             "step 5: RAT step"),
            ("a step with no hints", _four, "5 0 0\n",
             "step 5: no conflict"),
            ("a new variable", _four, "5 3 0 1 0\n",
             "step 5: unknown variable"),
            ("a proof cut short", _four, _two, "step 5: no empty clause"),
            ("a proof cut in a step", _four, _two + "6 0 5 3",
             "step 6: bad syntax"),
            ("no proof", _four, "", "step 0: no empty clause"),
            ("a word", _four, "5 2 0 one 0\n", "step 5: bad syntax"),
            ("fewer clauses than the header says",
             _four.replace("2 4", "2 5"), _two + _end, "bad CNF"),
            ("more clauses than the header says",
             _four.replace("2 4", "2 3"), _two + _end, "bad CNF"),
            ("a variable over the header's", _four.replace("2 4", "1 4"),
             _two + _end, "bad CNF"),
            ("a clause with no end", _four[:-2], _two + _end, "bad CNF"),
            ("no header", _four.partition("\n")[2], _two + _end, "bad CNF"),
            ("a word in the CNF", _four + "x 0\n", _two + _end, "bad CNF")):
        _got = lrat_says(_exe, _cnf, _proof)
        case(f"lrat: {_what}", _got == (
            _want if _want == "VERIFIED" else f"NOT VERIFIED: {_want}"), _got)
    _got = lrat_says(_exe, _four, "", 999)
    case("lrat: a CNF shorter than it says", _got == "NOT VERIFIED: bad CNF",
         _got)

    # Small formulas, whose assignments can all be tried. A proof is made for
    # one with no solution, then the formula, the proof or both are damaged.
    _r = random.Random(2017)

    def _damage(steps):
        steps = [[i, list(c), list(h)] for i, c, h in steps]
        s = _r.choice(steps)
        how = _r.randrange(6)
        if how == 0:
            s[2][_r.randrange(2)] = _r.randrange(1, steps[-1][0])
        elif how == 1:
            s[2].pop(_r.randrange(2))
        elif how == 2 and len(steps) > 1:
            steps.remove(s)
        elif how == 3 and s[1]:
            s[1].pop(_r.randrange(len(s[1])))
        elif how == 4 and s[1]:
            k = _r.randrange(len(s[1]))
            s[1][k] = -s[1][k]
        else:
            s[2].reverse()
        return steps

    def _fuzz(exe, tries):
        """Proofs refused that are good; formulas said to have no solution
           that have one; and how many damaged ones had, and had not."""
        refused = lies = open_ = shut = 0
        while open_ < tries:
            n = _r.randrange(2, 5)
            cs = [[x * _r.choice((1, -1)) for x in
                   _r.sample(range(1, n + 1), _r.randrange(1, min(n, 3) + 1))]
                  for _ in range(_r.randrange(4, 24))]
            if solvable(n, cs):
                continue
            # Without what it can spare, so that damage is felt.
            for c in list(cs):
                if not solvable(n, [x for x in cs if x is not c]):
                    cs = [x for x in cs if x is not c]
            steps = tree_proof(cs, n)
            if not steps:
                continue
            refused += lrat_says(exe, cnf_text(n, cs), lrat_text(steps)) \
                != "VERIFIED"
            worse = [list(c) for c in cs]
            k = _r.randrange(len(cs))
            if _r.randrange(2):
                worse[k] = [1, -1]
            else:
                worse[k][0] = -worse[k][0]
            for c, p in ((worse, steps), (cs, _damage(steps)),
                         (worse, _damage(steps))):
                yes = lrat_says(exe, cnf_text(n, c), lrat_text(p)) \
                    == "VERIFIED"
                can = solvable(n, c)
                open_, shut = open_ + can, shut + (not can)
                lies += yes and can
        return refused, lies, open_, shut
    _refused, _lies, _open, _shut = _fuzz(_exe, 300)
    case("lrat: good proofs are accepted", _refused == 0, f"{_refused}")
    case("lrat: nothing with a solution is said to have none", _lies == 0,
         f"{_lies} of {_open}")
    _, _lies, _, _ = _fuzz(_wrong, 40)
    case("lrat: and a checker that needs no conflict is caught at it",
         _lies > 0)

    # What the theorem does not reach: that the clauses are the file's.
    _it, _differ = Interp(_ld, LRAT), []
    for _ in range(40):
        _n = _r.randrange(1, 40)
        _cs = [[_r.randrange(1, _n + 1) * _r.choice((1, -1))
                for _ in range(_r.randrange(0, 5))]
               for _ in range(_r.randrange(0, 9))]
        _text = "".join(_r.choice(("", "c 1 0\n", "\n", " \t\r\n"))
                        for _ in range(3)) + f"p cnf {_n}  {len(_cs)}\n"
        for _c in _cs:
            _text += "".join(f"{x}{_r.choice((' ', '  ', chr(10), chr(9)))}"
                             for x in [*_c, 0]) + _r.choice(("", "\nc 5 0\n"))
        _text += _r.choice(("", "%\n0\n"))
        _f = _it.call("cnf", [[Record("Byte", {"b": b})
                               for b in _text.encode()], 0, len(_text)]).fields
        _ls = [x.fields["x"] for x in _f["lits"]]
        _back = [[(x // 2 + 1) * (-1 if x % 2 else 1) for x in
                  _ls[s.fields["from"]:s.fields["to"]]] for s in _f["spans"]]
        if _f["why"] or _back != _cs or _f["nlits"] != 2 * _n:
            _differ.append(_text)
    case("lrat: the CNF is read as Python reads it", not _differ,
         f"{_differ[:1]}")

# The solver that checks its own proofs. It is not proved right, so what
# matters is that a wrong one is not believed.
SATLIBS = os.path.join(ROOT, "benchmarks", "satlib")
CHECKED = os.path.join(SATLIBS, "checked.hew")
with tempfile.TemporaryDirectory() as _t:
    _exe, _chk = os.path.join(_t, "checked"), os.path.join(_t, "lrat")
    hewc.build(CHECKED, "main", _exe)
    compiled(_ld, _lc, LRAT, "main", _chk)

    def _solved(exe, cnf):
        g = subprocess.run([exe], text=True, input=cnf, capture_output=True)
        said, _, rest = g.stdout.partition("\n")
        return said, rest

    _r, _bad, _both = random.Random(250), [], set()
    _some = []
    for _ in range(300):
        _n = _r.randrange(1, 13)
        _cs = [[x * _r.choice((1, -1)) for x in
                _r.choices(range(1, _n + 1), k=_r.choice((1, 2, 3, 3, 3, 3)))]
               for _ in range(_r.randrange(1, 5 * _n + 2))]
        if not _r.randrange(40):
            _cs.append([])
        _some.append((_n, _cs, solvable(_n, _cs)))
        _said, _rest = _solved(_exe, cnf_text(_n, _cs))
        _both.add(_said)
        if _said != ("s SATISFIABLE" if _some[-1][2] else "s UNSATISFIABLE") \
                or not _some[-1][2] and lrat_says(
                    _chk, cnf_text(_n, _cs), _rest) != "VERIFIED":
            _bad.append((_cs, _said))
    case("satlib: answers as trying every assignment does, with a proof",
         not _bad and len(_both) == 2, f"{_bad[:1]}")

    # Broken solvers, compiled as they are: none is claimed to be proved.
    for _f in ("checked.hew", "lrat.hew"):
        shutil.copy(os.path.join(SATLIBS, _f), _t)
    _src = open(os.path.join(SATLIBS, "satlib.hew"), encoding="utf-8").read()
    for _what, _old, _new in (
            ("finds a solution and says there is none",
             "status = if s.bad { 3 } else { 1 };", "status = 0;"),
            ("learns the wrong literal", "out.ls[0].x = neg(l);",
             "out.ls[0].x = l;"),
            ("leaves out the reasons", "p.used[l / 2].on = p.on;", "")):
        case(f"satlib: the text to break, so that it {_what}, occurs once",
             _src.count(_old) == 1, str(_src.count(_old)))
        with open(os.path.join(_t, "satlib.hew"), "w") as _f:
            _f.write(_src.replace(_old, _new))
        _x = os.path.join(_t, "wrong")
        _p = os.path.join(_t, "checked.hew")
        compiled(*hewc.program(_p), _p, "main", _x)
        _said = [(_solved(_x, cnf_text(n, cs))[0], can)
                 for n, cs, can in _some]
        case(f"satlib: one that {_what} is found out",
             ("s UNSATISFIABLE", True) not in _said
             and any(x == "s UNKNOWN" for x, _ in _said),
             f"{[(x, _said.count(x)) for x in set(_said)]}")
