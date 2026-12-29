"""Verification conditions, and proofs kept."""
import os
import tempfile
import z3

from common import ROOT, call, case, ex, have_z3
import hewvc
from hewast import parse
from hewrun import Checker, Interp, Record

if have_z3():
    import collections, glob                                       # noqa: E402

    tally = collections.Counter()
    refuted, spent = [], 0
    for _p in sorted(glob.glob(os.path.join(ROOT, "examples", "*.hew"))):
        _d = parse(open(_p, encoding="utf-8").read(), _p)
        _c = Checker(_d, _p)
        if _c.check():
            continue                       # the rejection suites
        for o in hewvc.verify(_c):
            tally[o.result.kind] += 1
            spent += max(o.result.cost, 0)
            if o.result.kind == "REFUTED":
                refuted.append((os.path.basename(_p), o.owner, o.kind))

    # `loop.hew`'s `broken` is a deliberate rejection case: its measure
    # does not fall and it must be refuted. Everything else must not be,
    # so the expected set is named rather than merely tolerated — a
    # whitelist that says "this one, for this reason" is a check; one
    # that says "some failures are fine" is not.
    EXPECTED_REFUTED = {("loop.hew", "broken", "loop measure falls")}
    case("the deliberate rejection case is still refuted",
         EXPECTED_REFUTED <= set(refuted), f"{sorted(refuted)}")
    case("and nothing else in the corpus is",
         not (set(refuted) - EXPECTED_REFUTED),
         f"{sorted(set(refuted) - EXPECTED_REFUTED)}")
    case("and the corpus states enough to be worth proving",
         sum(tally.values()) >= 70, f"{sum(tally.values())} obligations")
    case("everything else is proved",
         tally["PROVED"] + len(refuted) == sum(tally.values()), f"{tally}")
    # Nobody uses a slow compiler. Counted in solver steps, so it says the
    # same on any machine; the whole corpus is a few seconds.
    case("and cheaply", spent < 8_000_000, f"{spent} steps")

    # Indexing in a specification is allowed and OBLIGATED. The ban it
    # replaced made the ordering property of every array-backed
    # structure unstateable, so authors stated weaker ones. Partiality
    # is a proof obligation here, as it is for `the`.
    _IDX = ("type C = { v: u32 }\n"
            "fn unsafe_read(xs: list<C>, i: u32) -> u32 uses { } "
            "{ xs[i].v }\n"
            "fn safe_read(xs: list<C>, i: u32) -> u32 requires i < len(xs) "
            "uses { } { xs[i].v }\n")
    _c = Checker(parse(_IDX, "<idx>"), "<idx>")
    case("indexing is no longer refused in a specification",
         _c.check() == [], f"{_c.check()}")
    _v = {(o.owner, o.result.kind) for o in hewvc.verify(_c)
          if o.kind == "index in range"}
    case("an unbounded index is refuted, a bounded one proved",
         ("unsafe_read", "REFUTED") in _v and ("safe_read", "PROVED") in _v,
         f"{sorted(_v)}")

    # Aliasing a refined record's list and writing through the alias.
    # §14 retired in-place list mutation for exactly this reason, and
    # indexed writes reintroduced it until a list became a value on
    # binding. A record is NOT copied: that duplicates a linear value.
    _AL = ("type C = { v: u32 }\n"
           "type Bx = { cells: list<C> }\n"
           "    where all i in 0 .. len(cells) :: cells[i].v <= 10\n"
           "fn sneak(b: &mut Bx) -> bool requires len(b.cells) > 2\n"
           "    uses { clock.deadline }\n"
           "{ let xs = b.cells; xs[2].v = 999; true }\n")
    _da = parse(_AL, "<al>")
    _ia = Interp(_da, "<al>")
    _bx = Record("Bx", {"cells": [Record("C", {"v": 1}), Record("C", {"v": 2}),
                                  Record("C", {"v": 3})]})
    _ia.call("sneak", [_bx])
    case("a write through an aliased list cannot escape the where",
         _bx.fields["cells"][2].fields["v"] == 3,
         f'{_bx.fields["cells"][2].fields["v"]}')

    _LN = ("linear type Tok = { id: u32 } discharged_by burn\n"
           "fn burn(t: Tok) -> bool uses { } { true }\n"
           "fn dup(t: Tok) -> bool uses { } "
           "{ let a = t; burn(a); burn(t) }\n")
    _il = Interp(parse(_LN, "<ln>"), "<ln>")
    case("binding a record does not duplicate a linear value",
         call(_il, "dup", [Record("Tok", {"id": 1})])[0] == "error")

    # An in-place write through an index. Previously the whole
    # enclosing function was unmodelled, which is every array-backed
    # structure's sift, swap and push.
    _WR = ("type C = { v: u32 }\ntype B = { cells: list<C> }\n"
           "fn put(b: &mut B, i: u32, x: u32) -> bool\n"
           "    requires i < len(b.cells)\n"
           "    ensures b.cells[i].v == x, len(b.cells) == old(len(b.cells))\n"
           "    uses { } { b.cells[i].v = x; true }\n")
    _cw = Checker(parse(_WR, "<wr>"), "<wr>")
    _cw.check()
    _wv = {(o.kind, o.result.kind) for o in hewvc.verify(_cw)}
    case("an indexed write is modelled, not refused",
         ("body satisfies its contract", "PROVED") in _wv, f"{sorted(_wv)}")

    # An empty collection can be bound, because the type can be written
    # at the binding — which the error message had long claimed.
    _EM = ("type C = { v: u32 }\n"
           "fn build() -> list<C> uses { } "
           "{ let xs: list<C> = []; append(xs, C { v: 1 }) }\n"
           "fn lies() -> list<C> uses { } { let ys: list<C> = 7; ys }\n")
    _ce = Checker(parse(_EM, "<em>"), "<em>")
    _ee = _ce.check()
    case("an empty list literal can be bound with a declared type",
         len(_ee) == 1 and "declared" in _ee[0], f"{_ee}")

    # A range quantifier says what an element quantifier cannot: a claim
    # about POSITIONS. Without it the heap property is unwritable.
    _RNG = ("type C = { v: u32 }\n"
            "type H = { cells: list<C>, n: u32 }\n"
            "    where n < len(cells),\n"
            "          all i in 2 .. n :: cells[i / 2].v <= cells[i].v\n")
    _cr = Checker(parse(_RNG, "<rng>"), "<rng>")
    case("a range quantifier states a property of positions",
         _cr.check() == [], f"{_cr.check()}")

    # THE property: what the generator cannot express, it refuses to tick.
    _src = ("effect io { put(x: u32) -> bool }\n"
            "fn f(n: u32) -> u32 requires io.put(n) uses { io.put } { n }")
    _c = Checker(parse(_src, "<vc>"), "<vc>")
    _c.check()
    _obs = hewvc.verify(_c)
    case("an obligation the generator cannot express is UNMODELLED",
         any(o.result.kind == "UNMODELLED" for o in _obs), f"{_obs}")
    case("...and never PROVED",
         not any(o.result.kind == "PROVED" and "precondition" in o.kind
                 for o in _obs))

    # The bounds the solver forced are load-bearing: take one away and the
    # claim becomes refutable again. The Gauss-sum identity is false in
    # modular arithmetic, and no test could find that — the interpreter's
    # integers do not wrap.
    _unbounded = """
fn sum_to(n: u32) -> u32
    requires n >= 0
    ensures  result == n * (n + 1) / 2
    uses     { clock.deadline }
{
    let total = 0;
    let i = 0;
    while i < n invariant total == i * (i + 1) / 2, i <= n decreases n - i
    { i = i + 1; total = total + i; };
    total
}
"""
    _c = Checker(parse(_unbounded, "<gauss>"), "<gauss>")
    _c.check()
    case("without its bound, the Gauss-sum invariant is REFUTED with a witness",
         any(o.result.kind == "REFUTED" for o in hewvc.verify(_c)))

    # determinism, per the rule rig 1b established: pinned seed, step
    # bound, and the SMT-LIB form hashed so a proof is re-checkable
    _c = Checker(parse(open(ex("cidr.hew"), encoding="utf-8").read(),
                       ex("cidr.hew")), ex("cidr.hew"))
    _c.check()
    _h1 = [o.result.digest for o in hewvc.verify(_c)]
    _c2 = Checker(parse(open(ex("cidr.hew"), encoding="utf-8").read(),
                        ex("cidr.hew")), ex("cidr.hew"))
    _c2.check()
    _h2 = [o.result.digest for o in hewvc.verify(_c2)]
    case("the same program produces the same queries, hash for hash",
         _h1 == _h2 and any(_h1), f"{_h1[:3]} vs {_h2[:3]}")

    # What is not going to be read is not written down, and that is all the
    # difference it makes.
    _quick = hewvc.verify(_c, written=False)
    case("a proof nobody will re-ask is the same proof, without the hashes",
         [(o.kind, o.line, o.result.kind) for o in _quick]
         == [(o.kind, o.line, o.result.kind) for o in hewvc.verify(_c)]
         and not any(o.result.digest for o in _quick))

    # An obligation that simplifies to a fact is not searched for. Searching
    # must say the same, and one that only resembles a fact is searched for.
    _asked, _keep = [], hewvc.Already.discharge

    def _both(self, facts, goal):
        r = _keep(self, facts, goal)
        near = [f for f in facts if self.form(f) == self.form(goal)]
        if near:
            _asked.append((r.kind, hewvc.discharge(
                self.z3, near[:1], goal).kind))
        return r
    hewvc.Already.discharge = _both
    try:
        hewvc.verify(_c, workers=1)
    finally:
        hewvc.Already.discharge = _keep
    case("what is settled by being known already, a search settles too",
         len(_asked) > 5 and set(_asked) == {("PROVED", "PROVED")},
         f"{len(_asked)} {set(_asked)}")
    _x = z3.Int("x")
    _al = hewvc.Already(z3, set())
    case("a goal that is not quite a fact is not taken for one",
         [_al.discharge((_x >= 3,), g).kind
          for g in (_x >= 3, 3 <= _x, _x >= 2, _x > 3, _x <= 3)]
         == ["PROVED"] * 3 + ["REFUTED"] * 2)

    # A proof is kept until something it saw changes, and no longer.
    import hewcache
    _CACHED = '''type Low = u32 where this <= 10
type Box = { n: Low }
type Case = { b: Box, m: u32 }
effect meter { read(k: u32) -> u32 requires k <= 5 }
fact small(n: u32) -> bool { n <= 20 }
fn low(n: u32) -> u32
    requires n <= 100
    ensures  result <= 10
    uses     { }
{ if n > 10 { 10 } else { n } }
fn uses_low(n: u32) -> u32
    requires n <= 100
    ensures  small(result)
    uses     { }
{ low(n) + 10 }
fn unbox(c: Case) -> u32
    ensures result <= 10
    uses    { }
{ c.b.n }
fn metered() -> u32
    uses { meter.read }
{ meter.read(5) }
fn down(n: u32) -> u32
    decreases n
    uses      { clock.deadline }
{ if n == 0 { other(n) } else { down(n - 1) } }
fn other(n: u32) -> u32
    decreases n
    uses      { clock.deadline }
{ if n == 0 { 0 } else { other(n - 1) } }
'''

    def _kept(src):
        """(what is not proved, what was asked again), with proofs kept."""
        c = Checker(parse(src, "<kept>"), "<kept>")
        c.check()
        assert not c.errors, c.errors[:2]
        ps, again = hewcache.Proofs(c), []
        ps.holds = lambda job, holds=ps.holds: holds(job) or bool(
            again.append(job[1]))
        bad = {(o.owner, o.kind) for o in hewvc.verify(
            c, written=False, proofs=ps, workers=1)
            if o.result.kind != "PROVED"}
        cold = {(o.owner, o.kind) for o in hewvc.verify(c, workers=1)
                if o.result.kind != "PROVED"}
        assert bad == cold, (bad, cold)
        return {o for o, _ in bad}, set(again)

    with tempfile.TemporaryDirectory() as _t:
        _env = os.environ.get("XDG_CACHE_HOME")
        os.environ["XDG_CACHE_HOME"] = _t
        try:
            _first = _kept(_CACHED)
            case("kept proofs: everything is asked once, and then nothing",
                 _first == (set(), {"Low", "low", "uses_low", "small", "unbox",
                                    "metered", "down", "other"})
                 and _kept(_CACHED) == (set(), set()), f"{_first}")
            for _why, _a, _b, _bad, _again in (
                    ("nothing is asked for having moved",
                     "type Low", "\n\n// moved\ntype Low", set(), set()),
                    ("a body is its own affair", "{ if n > 10 { 10 }",
                     "{ if n >= 10 { 10 }", set(), {"low"}),
                    ("a promise is its callers' as well", "result <= 10\n    uses     { }\n{ if",
                     "result <= 11\n    uses     { }\n{ if", {"uses_low"}, {"low", "uses_low"}),
                    ("a fact is its body", "{ n <= 20 }", "{ n <= 19 }",
                     {"uses_low"}, {"small", "uses_low"}),
                    ("a type is what it is made of, all the way down",
                     "this <= 10", "this <= 11", {"unbox"}, {"Low", "unbox"}),
                    ("an operation is what it requires", "k <= 5", "k <= 4",
                     {"metered"}, {"metered"}),
                    ("a function is in a cycle that another one closes",
                     "{ if n == 0 { 0 } else { other(n - 1) } }",
                     "{ if n == 0 { 0 } else { down(n - 1) } }",
                     {"down"}, {"down", "other"})):
                assert _CACHED.count(_a) == 1, _a
                _got = _kept(_CACHED.replace(_a, _b))
                case(f"kept proofs: {_why}", _got == (_bad, _again), f"{_got}")
            case("kept proofs: two that differ in what they call keep both",
                 _kept(_CACHED) == (set(), set()), "asked again")
            _twice = _CACHED.replace("n <= 20", "n <= 19")
            case("kept proofs: what is not proved is not kept",
                 _kept(_twice) == ({"uses_low"}, {"uses_low"}))
            hewvc.RLIMIT += 1
            _other = _kept(_CACHED)
            hewvc.RLIMIT -= 1
            case("kept proofs: another prover's are not this one's",
                 _other[1] == _first[1], f"{_other}")
        finally:
            os.environ.pop("XDG_CACHE_HOME")
            if _env is not None:
                os.environ["XDG_CACHE_HOME"] = _env
    def _will_not(f, *errors):
        try:
            f()
        except errors:
            return True
        return False
    _s = hewcache.Sight(_c)
    case("the prover can look at nothing without its being noted",
         _will_not(lambda: list(_s.types), TypeError)
         and _will_not(lambda: _s.decls, AttributeError)
         and not _s.log and ("fns", "nobody") in
         (_s.fns.get("nobody"), _s.log)[1])
    import fuzzcache
    _w, _tried, _reused = fuzzcache.fuzz(16, "suite")
    case("kept proofs leave unproved just what a fresh prover does",
         not _w and _tried > 4 and _reused > 20,
         f"{_w[:1]} {_tried} {_reused}")

    # The call graph is taken apart once, however many functions ask.
    _n, _keep = [], Checker.components
    Checker.components = lambda self, g: _n.append(1) or _keep(self, g)
    try:
        _c3 = Checker(parse(open(ex("cidr.hew"), encoding="utf-8").read(),
                            ex("cidr.hew")), ex("cidr.hew"))
        _c3.check()
        _once, _c3._graph = len(_n), None
        _c3.sccs()
    finally:
        Checker.components = _keep
    case("the call graph is taken apart once, and again if it is another",
         (_once, len(_n)) == (1, 2), f"{_once} {len(_n)}")

    # a refined type's `where` is a free hypothesis about its values
    _src = ("type B = { n: u32 } where n <= 10\n"
            "fn f(b: B) -> bool ensures result == true { b.n <= 10 }")
    _c = Checker(parse(_src, "<ref>"), "<ref>")
    _c.check()
    case("a refinement is assumed of every value of its type",
         all(o.result.kind == "PROVED" for o in hewvc.verify(_c)),
         f"{[(o.kind, o.result.kind) for o in hewvc.verify(_c)]}")
