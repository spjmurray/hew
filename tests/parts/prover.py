"""`check` proves; every tool; verdicts, numbers and the fuzzer."""
import os
import sys

from common import ROOT, call, case, ex, have_z3
import hewvc
from hewast import parse
from hewnum import Bits, Integers
from hewrun import Checker, Interp

if have_z3():
    # An effect's precondition is a call's precondition like any other. It
    # used to be matched as text by the static checks, which refused true
    # programs; the prover owes it now, so `check` has to run the prover
    # or the RBAC bypass would pass.
    print("check proves")
    import io, contextlib, tempfile                                # noqa: E402
    import hew                                                     # noqa: E402

    def _check(src):
        with tempfile.TemporaryDirectory() as d:
            os.mkdir(os.path.join(d, "x"))
            p = os.path.join(d, "x", "p.hew")
            open(p, "w", encoding="utf-8").write(src)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = hew.main(["hew", "check", p])
            return code, out.getvalue()

    _id = open(ex("identity.hew"), encoding="utf-8").read()
    _good = _id[:_id.index("// The injected route")]

    # Every tool sees the whole program, and says which file is at fault.
    for _f in ("quota", "service"):
        _out = io.StringIO()
        with contextlib.redirect_stdout(_out):
            _code = hew.main(["hew", "check",
                              os.path.join(ROOT, "examples", "mod",
                                           _f + ".hew")])
        case(f"mod/{_f}.hew passes check", _code == 0, _out.getvalue())
    with tempfile.TemporaryDirectory() as _t:
        open(os.path.join(_t, "dep.hew"), "w").write(
            "// one\n// two\nfn bad(n: u32) -> u32 { n + 1 }\n")
        open(os.path.join(_t, "app.hew"), "w").write(
            "use dep { bad }\nfn f(n: u32) -> u32 { bad(n) }\n")
        _out = io.StringIO()
        with contextlib.redirect_stdout(_out):
            _code = hew.main(["hew", "check", os.path.join(_t, "app.hew")])
    case("a fault in a dependency is reported in the dependency",
         _code == 1 and "dep.hew:3: REFUTED overflow" in _out.getvalue(),
         _out.getvalue())
    _bypass = _id[:_id.index("// Undeclared effect")]
    _r = _check(_good)
    case("the org-scoped route to authority.store passes",
         _r[0] == 0, _r[1])
    _r = _check(_bypass)
    case("the project-scoped one is refused, and named",
         _r[0] == 1 and "bulk_attach_roles calls authority.store" in _r[1]
         and "REFUTED" in _r[1], _r[1])
    _eff = ("effect store {{ put(n: u32) -> bool requires n <= 10 }}\n"
            "fn f(n: u32) -> bool requires n <= {} uses {{ store.put }} "
            "{{ store.put(n) }}\n")
    case("a stronger bound than the effect asks for is enough",
         _check(_eff.format(5))[0] == 0, _check(_eff.format(5))[1])
    case("a weaker one is not", _check(_eff.format(11))[0] == 1)
    _keep = sys.modules["z3"]
    sys.modules["z3"] = None                    # as if not installed
    try:
        _r = _check(_good)
    finally:
        sys.modules["z3"] = _keep
    case("without a solver, check fails",
         _r[0] == 1 and "nothing is proved" in _r[1], _r[1])

    # A verdict is a function of the question, not of what was asked before.
    def _verdicts(only=None):
        c = Checker(parse(open(ex("dpll.hew"), encoding="utf-8").read(),
                          "d"), "d")
        c.check()
        return [(o.owner, o.kind, o.line, o.result.kind, o.result.cost)
                for o in hewvc.verify(c, only)]
    case("asking alone or among others gives the same verdict and cost",
         _verdicts({"propagate"})
         == [o for o in _verdicts() if o[0] == "propagate"])

    # Numbers have one meaning and two renderings. Both must raise the same
    # obligations, and neither may prove what the other refutes.
    for _n in ("batch", "chan", "deadline", "loop"):
        _c = Checker(parse(open(ex(_n + ".hew"), encoding="utf-8").read(),
                           _n), _n)
        _c.check()
        _two = [[((o.owner, o.kind, o.line, o.note), o.result.kind)
                 for o in hewvc.verify(_c, None, (_how,))]
                for _how in (Integers, Bits)]
        case(f"{_n}: integers and bits agree",
             [k for k, _ in _two[0]] == [k for k, _ in _two[1]]
             and not any({a, b} == {"PROVED", "REFUTED"}
                         for (_, a), (_, b) in zip(*_two)), f"{_two}")

    # A digest is of the whole query. These two differ only deep inside a
    # long formula, and once shared one.
    def _deep(k):
        steps = "; ".join(f"if n == {i} {{ r = 1; true }} else {{ true }}"
                          for i in range(40))
        c = Checker(parse("fn f(n: u32) -> u32 ensures result <= 5 "
                          f"{{ let r = 0 + {k}; {steps}; r }}", "<d>"), "<d>")
        c.check()
        return c
    _two = [hewvc.verify(_deep(k))[-1].result for k in (2, 9)]
    case("two different queries have two digests",
         [r.kind for r in _two] == ["PROVED", "REFUTED"]
         and _two[0].digest != _two[1].digest, f"{[r.kind for r in _two]}")

    # Two renderings of one type, side by side. Sharing a solver context,
    # the second replaced the first, and `put` was found to contradict
    # itself: a contradiction proves anything, so this must not prove.
    _c = Checker(parse("""
type Cell = { v: u32 }
type Box = { cells: list<Cell> }
fn mask(c: Cell) -> u32 { c.v & 7 }
fn put(b: &mut Box, i: u32, x: u32) -> u32
    requires i < len(b.cells)
    ensures  result == 5
{ b.cells[i].v = x; x }""", "<c>"), "<c>")
    _c.check()
    _bad = [(o.owner, o.kind, o.result.kind) for o in hewvc.verify(_c)
            if o.result.kind != "PROVED"]
    case("one rendering cannot contradict the other",
         _bad == [("put", "body satisfies its contract", "REFUTED")],
         f"{_bad}")

    # A builtin over "some integer" gives back that integer's type.
    for _label, _src, _ok in [
        ("abs of an i32 is an i32",
         "fn f(n: i32) -> i32 requires n > -9, n < 9 { abs(n) - 5 }", True),
        ("min of two u32s is not a u8",
         "fn f(a: u32, b: u32) -> u8 { min(a, b) }", False),
        ("min does not mix signs",
         "fn f(a: u32, b: i32) -> u32 { min(a, b) }", False),
    ]:
        _d = parse(_src, "<n>")
        case(_label, (Checker(_d, "<n>").check() == []) == _ok,
             f"{Checker(_d, '<n>').check()}")
    _it = Interp(parse("fn f(n: i32) -> i32 { abs(n) - 5 }", "<n>"), "<n>")
    case("...at run time too", call(_it, "f", [-1]) == ("ok", -4),
         f"{call(_it, 'f', [-1])}")
    # A sum no bitvector solver finished, and a mask no integer one did.
    for _label, _src in [
        ("a sum proves", "fn f(n: u32, r: u32, d: u32) -> u32\n"
         "    requires n > 0, n <= 65535, r <= 65535, d <= (n - 1) * 65535\n"
         "    ensures result <= n * 65535\n{ r + d }"),
        ("a mask proves", "fn f(a: u32) -> u32 ensures result % 8 == 0\n"
         "{ a & 4294967288 }"),
    ]:
        _c = Checker(parse(_src, "<n>"), "<n>")
        case(_label, not _c.check() and all(
            o.result.kind == "PROVED" for o in hewvc.verify(_c)),
            f"{[(o.kind, o.result) for o in hewvc.verify(_c)]}")

    # Law 6. A short run of the fuzzer; `tests/fuzz.py` runs a long one,
    # and `--break` shows it can see what it is looking for.
    import fuzz                                                    # noqa: E402
    _holes, _tried = fuzz.fuzz(40, "suite")
    case("no falsehood proves, over random programs",
         not _holes and _tried > 30, f"{_tried} tried: {_holes[:1]}")

    # What one call rule bought: things that needed a workaround, or could
    # not be said, and now simply hold.
    print("one rule")
    for _label, _src in [
        ("a loop ended by a flag needs no flag in its measure", """
fn f(n: u32) -> u32 requires n < 100 uses { clock.deadline }
{ let i = 0; let go = true;
  while go invariant i <= n decreases n - i
  { if i < n { i = i + 1; true } else { go = false; true } }; i }"""),
        ("a measure need not be defined where the loop never runs", """
fn f(cap: u32) -> u32 requires cap < 100 uses { clock.deadline }
{ let i = 1; while i < cap invariant i >= 1 decreases cap - i
  { i = i + 1 }; i }"""),
        ("a call in a loop guard is a call", """
type C = { n: u32 } where n <= 9
fn take(c: &mut C) -> bool ensures result ==> c.n < old(c.n), c.n <= old(c.n)
{ if c.n > 0 { c.n = c.n - 1; true } else { false } }
fn f(c: &mut C) -> bool uses { clock.deadline }
{ while take(c) decreases c.n { let k = 0 }; true }"""),
        ("a handled raise is an exit like any other", """
fn g(x: u32) -> u32 ensures result == x, x <= 9 fails { Big when x > 9 }
{ if x > 9 { raise Big } else { x } }
fn f(x: u32) -> u32 ensures result <= 9
{ let y = g(x) else { Big => 0 }; y }"""),
        ("a match knows which arm it is in", """
type S = | A(u32) | B
fn f(s: S) -> u32 ensures s == B ==> result == 0
{ match s { A(n) => n, B => 0 } }"""),
    ]:
        _d = parse(_src, "<one>")
        _c = Checker(_d, "<one>")
        _e = _c.check()
        _o = [(o.owner, o.kind, o.note, o.result.kind)
              for o in hewvc.verify(_c) if o.result.kind != "PROVED"]
        case(_label, not _e and not _o, f"{_e} {_o}")
    _it = Interp(parse("""
fn f(cap: u32) -> u32 uses { clock.deadline }
{ let i = 1; while i < cap decreases cap - i { i = i + 1 }; i }""", "<m>"),
                 "<m>")
    case("...and the interpreter agrees", call(_it, "f", [0]) == ("ok", 1))
    _it = Interp(parse("fn f(a: i32, b: i32) -> i32 requires b != 0 "
                       "{ (a / b) * 100 + a % b }", "<d>"), "<d>")
    case("division is towards zero, as the prover has it",
         call(_it, "f", [-7, 2]) == ("ok", -301),
         f"{call(_it, 'f', [-7, 2])}")

    # What the guide says proves as it stands, does.
    with open(os.path.join(ROOT, "docs", "GUIDE.md"), encoding="utf-8") as _f:
        _src = _f.read().split("which prove as they stand:")[1] \
            .split("```hew\n")[1].split("```")[0]
    _c = Checker(parse(_src, "<guide>"), "<guide>")
    _e = _c.check()
    _o = [(o.owner, o.kind, o.note) for o in hewvc.verify(_c)
          if o.result.kind != "PROVED"]
    case("the shapes in the guide prove", not _e and not _o, f"{_e} {_o}")

    # The cost of a proof is the question's own. Types it does not mention
    # once came along and changed it, and three proofs were lost by adding
    # two records to a library.
    _src = """
type Link = { prev: u32, next: u32 }
type O = { links: list<Link>, n: u32 } where n < len(links)
fact ring(o: O) -> bool
{ all i in 0 .. o.n + 1 :: o.links[i].next <= o.n && o.links[i].prev <= o.n
  && o.links[o.links[i].next].prev == i }
fn f(o: &mut O, i: u32) -> bool
    requires i <= o.n, ring(o) ensures o.n == old(o.n), len(o.links) > 0
{ o.links[i].prev = o.links[i].prev; true }"""
    _more = "type A = { s: u32 }\ntype B = { at: list<A> } where len(at) == 9\n"
    _cost = []
    for _t in (_src, _more + _src, _src + "\n" + _more):
        _c = Checker(parse(_t, "<o>"), "<o>")
        _c.check()
        _cost.append([(o.result.kind, o.result.cost)
                      for o in hewvc.verify(_c, only={"f"})])
    case("a proof costs what it does whatever else is in the program",
         _cost[0] and _cost[0] == _cost[1] == _cost[2]
         and any(c > 0 for _, c in _cost[0]), f"{_cost}")

    # A write to a field of a record in a list gives a term made of the one
    # before, and every fact after it is made of that. What a fact speaks of
    # was found by going through all of it each time, which was more than half
    # the proof of a long function. Counted in terms, not in seconds.
    _src = """
type Cell = { v: u32 }
type Row = { a: u32, b: u32, c: u32, d: u32, e: u32, fs: list<Cell> }
type All = { rows: list<Row>, err: u32 }
fn step(w: &mut All, t: u32) -> bool
{ if t >= len(w.rows) { false } else {
    if w.rows[t].a != 0 {
      if w.rows[t].b >= w.rows[t].a { w.rows[t].b = w.rows[t].b - w.rows[t].a; true }
      else { w.err = 1; false };
      w.rows[t].a = 0; true } else { false };
    let d = w.rows[t].c;
    if d >= 64 || d >= len(w.rows[t].fs) { w.err = 2; false } else {
      w.rows[t].fs[d].v = t; w.rows[t].c = d + 1; w.rows[t].d = t;
      w.rows[t].e = w.rows[t].b; true } } }"""
    _c = Checker(parse(_src, "<w>"), "<w>")
    _e = _c.check()
    import z3                                                      # noqa: E402
    _things, _kids = hewvc.Already.things, z3.ExprRef.children
    _inside, _looks, _terms, _wrong = [], [0], {}, []

    def _children(t):
        _looks[0] += bool(_inside)
        return _kids(t)

    def _every(z, f):
        """The terms of `f`, and what it speaks of, gone through afresh."""
        seen, names, every, todo = set(), set(), False, [f]
        while todo:
            t = todo.pop()
            if t.get_id() in seen:
                continue
            seen.add(t.get_id())
            if z.is_quantifier(t):
                every = True
                todo.append(t.body())
            elif z.is_app(t):
                if t.num_args() == 0 and t.sort().kind() in (
                        z.Z3_DATATYPE_SORT, z.Z3_UNINTERPRETED_SORT) \
                        and t.decl().kind() == z.Z3_OP_UNINTERPRETED:
                    names.add(t.decl().name())
                todo += _kids(t)
        return seen, (names, every)

    def _counted(self, f):
        _inside.append(1)
        out = _things(self, f)
        _inside.pop()
        seen, want = _every(self.z3, f)
        # An `Already` is held here, so that no two have one id.
        _terms.setdefault(id(self), (self, set()))[1].update(seen)
        if out != want:
            _wrong.append((f, out, want))
        return out
    hewvc.Already.things, z3.ExprRef.children = _counted, _children
    try:
        _o = {o.result.kind for o in hewvc.verify(_c, workers=1)}
    finally:
        hewvc.Already.things, z3.ExprRef.children = _things, _kids
    _all = sum(len(x) for _, x in _terms.values())
    case("what facts speak of is found by looking at each term once",
         not _e and _o == {"PROVED"} and 100 < _looks[0] <= _all,
         f"{_e} {_o}: {_looks[0]} looks at {_all} terms")
    case("...and is what going through all of each finds", not _wrong,
         f"{_wrong[:1]}")

    # z3 has an Int, a String and an Array of its own.
    _c = Checker(parse("""
type Int = { v: u32 }
type String = { a: list<Int> }
type Array = | Real(u32) | Seq
fn f(s: String, t: string, a: Array) -> u32 ensures result <= 9
{ if len(s.a) > 0 && s.a[0].v < 9 { s.a[0].v + 1 } else { 0 } }""",
                       "<i>"), "<i>")
    _e = _c.check()
    _o = [o.result.kind for o in hewvc.verify(_c)]
    case("a record may have the name of a type of z3's",
         not _e and _o and set(_o) == {"PROVED"}, f"{_e} {_o}")
