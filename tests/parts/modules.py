"""Modules and the variance law."""
import os

from common import ROOT, call, case, deep_stack, parse_fails
from hewrun import Checker, Interp

deep_stack()          # as it was when these ran after recurse.hew
# ─────────────────────────── modules and the variance law (hewmod.py)
#
# A language without a way to collaborate is a toy, and one that lets a
# collaborator break you silently is worse. The lockfile records the
# PROMISE, not just a hash: a hash says something changed, the recorded
# signature says whether the change was allowed.

print("modules")
import hewmod                                                      # noqa: E402
import tempfile, shutil                                            # noqa: E402

MOD = os.path.join(ROOT, "examples", "mod")
_d = hewmod.load(os.path.join(MOD, "service.hew"))
_names = {getattr(x, "name", None) for x in _d}
case("`use` resolves a module into one flat namespace",
     {"Quota", "room", "fits", "reserve", "admit"} <= _names, f"{_names}")
case("and the result checks as one program",
     Checker(_d, "service").check() == [], f"{Checker(_d, 'service').check()}")


def _mod(files):
    """A throwaway module tree."""
    d = tempfile.mkdtemp()
    for n, src in files.items():
        open(os.path.join(d, n), "w", encoding="utf-8").write(src)
    return d


BASE = """
type Q = { used: u32, cap: u32 } where used <= cap
fact fits(q: Q, want: u32) -> bool { want <= q.cap - q.used }
fact room(q: Q) -> u32 { q.cap - q.used }
fn take(q: Q, want: u32) -> u32
    requires fits(q, want)
    ensures  result <= q.cap
    fails    { Over when want > q.cap }
{ q.used + want }
"""


def _commit_then(revision, base=BASE):
    """Commit `base`, revise it, and return the variance findings."""
    d = _mod({"m.hew": base})
    decls = hewmod.load(os.path.join(d, "m.hew"))
    c = Checker(decls, "m")
    assert c.check() == [], c.errors
    lock = hewmod.write_lock(os.path.join(d, "hew.lock"), decls, c.sccs())
    open(os.path.join(d, "m.hew"), "w", encoding="utf-8").write(revision)
    decls2 = hewmod.load(os.path.join(d, "m.hew"))
    c2 = Checker(decls2, "m")
    errs = c2.check()
    out = hewmod.variance(c2, decls2, lock) if not errs else [("STATIC", "", str(errs))]
    shutil.rmtree(d, ignore_errors=True)
    return out


def _breaking(findings):
    return [f for f in findings if f[0] != "ok"]


case("an unchanged revision reports nothing", _commit_then(BASE) == [])

for label, frag, rev in [
    ("a strengthened precondition", "precondition STRENGTHENED",
     BASE.replace("requires fits(q, want)", "requires fits(q, want), want > 0")),
    ("a weakened postcondition", "postcondition WEAKENED",
     BASE.replace("ensures  result <= q.cap", "ensures  result <= q.cap + 1")),
    ("a grown `fails` row", "`fails` row grew",
     BASE.replace("{ Over when want > q.cap }",
                  "{ Over when want > q.cap, Denied when true }")),
    ("a grown `uses` row", "`uses` row grew",
     BASE.replace("    fails    { Over when want > q.cap }",
                  "    uses     { clock.deadline }\n    fails    { Over when want > q.cap }")),
    # `room` is not called from specification position in this module, so
    # this compiles locally and breaks only the consumers the author
    # cannot see. That is the case the lockfile exists for.
    ("a fact becoming a fn", "fact became fn",
     BASE.replace("fact room", "fn room")),
    ("a removal", "removed",
     BASE.replace("""fn take(q: Q, want: u32) -> u32
    requires fits(q, want)
    ensures  result <= q.cap
    fails    { Over when want > q.cap }
{ q.used + want }""", "")),
    ("a type becoming linear", "became `linear`",
     "linear " + BASE.replace("where used <= cap", "where used <= cap")
     .replace("type Q = { used: u32, cap: u32 }",
              "type Q = { used: u32, cap: u32 } discharged_by drop")
     .replace("fact fits", "fn drop(q: Q) -> bool { true }\nfact fits")
     .replace("{ q.used + want }", "{ let n = drop(q); n }")
     .replace("ensures  result <= q.cap", "")
     .replace("-> u32\n    requires fits(q, want)\n    \n",
              "-> bool\n    requires fits(q, want)\n")),
    ("a changed refinement", "refinement changed",
     BASE.replace("where used <= cap", "where used <= cap, cap > 0")),
    ("losing a body to the host", "trusted set may only shrink",
     BASE.replace("{ q.used + want }", "")),
]:
    f = _commit_then(rev)
    case(f"BREAKING: {label}",
         any(frag in m for sev, _, m in f if sev == "BREAKING"),
         f"{f}")

for label, frag, rev in [
    ("a weakened precondition", "precondition weakened",
     BASE.replace("requires fits(q, want)", "requires want <= q.cap - q.used")),
    ("a strengthened postcondition", "postcondition strengthened",
     BASE.replace("ensures  result <= q.cap",
                  "ensures  result <= q.cap, result >= q.used")),
    ("a shrunk `fails` row", "`fails` row shrank",
     BASE.replace("    fails    { Over when want > q.cap }", "")),
    ("a fn becoming a fact", "fn became fact",
     BASE.replace("""fn take(q: Q, want: u32) -> u32
    requires fits(q, want)
    ensures  result <= q.cap
    fails    { Over when want > q.cap }""",
                  """fact take(q: Q, want: u32) -> u32
    ensures  result <= q.cap""")),
]:
    f = _commit_then(rev)
    case(f"allowed: {label}",
         any(frag in m for _, _, m in f) and not _breaking(f), f"{f}")

# the lock is a promise, so it must be byte-identical for the same source
_d1 = _mod({"m.hew": BASE})
_x = hewmod.load(os.path.join(_d1, "m.hew"))
_c = Checker(_x, "m"); _c.check()
_a = hewmod.snapshot(_x, _c.sccs())
_b = hewmod.snapshot(hewmod.load(os.path.join(_d1, "m.hew")), _c.sccs())
case("the lockfile is deterministic for identical source", _a == _b)
case("and it records the promise, not only a digest",
     all("signature" in v and "requires" in v["signature"]
         for k, v in _a.items() if k == "take"), f"{_a.get('take')}")
shutil.rmtree(_d1, ignore_errors=True)

# rig 11: a measure is private only inside a singleton component
_rec = """
fn a(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { b(n - 1) } }
fn b(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { a(n - 1) } }
"""
_f = _commit_then(_rec.replace("fn a(n: u32) -> u32 decreases n",
                               "fn a(n: u32) -> u32 decreases n + 0"), _rec)
case("BREAKING: a measure changed inside a multi-member component",
     any("multi-member component" in m for sev, _, m in _f if sev == "BREAKING"),
     f"{_f}")

_single = """
fn down(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { down(n - 1) } }
"""
_f = _commit_then(_single.replace("decreases n\n", "decreases n + 0\n"), _single)
case("allowed: a measure changed inside a singleton component",
     not _breaking(_f), f"{_f}")

# ── names are a local view, which is what makes an ecosystem possible
ALPHA = ("type Budget = { left: u32 }\n"
         "fact fits(b: Budget, want: u32) -> bool { want <= b.left }\n")
BETA = ("type Slot = { free: u32 }\n"
        "fact fits(s: Slot, want: u32) -> bool { want <= s.free }\n")
APP = ("use alpha { Budget, fits as fits_budget }\n"
       "use beta  { Slot,   fits as fits_slot }\n"
       "fn both(b: Budget, s: Slot, want: u32) -> bool\n"
       "    requires fits_budget(b, want), fits_slot(s, want)\n"
       "{ fits_budget(b, want) && fits_slot(s, want) }\n")

d = _mod({"alpha.hew": ALPHA, "beta.hew": BETA, "app.hew": APP})
_x = hewmod.load(os.path.join(d, "app.hew"))
_n = sorted(getattr(y, "name", "") for y in _x)
case("two libraries exporting the same name are both usable",
     Checker(_x, "app").check() == [], f"{Checker(_x, 'app').check()}")
case("...disambiguated canonically, and only where they clash",
     "alpha$fits" in _n and "beta$fits" in _n and "Budget" in _n, f"{_n}")

# A clash renames the declaration, and only what refers to it. A local of
# the same name is the local: renaming it too put a name in the body that
# nothing declared, so whether a module checked depended on who else was
# in the program.
SHADOW = ("type Box = { size: u32 } where size <= 9\n"
          "type Opt = | No | Yes(u32)\n"
          "fn size() -> u32 uses { } { 9 }\n"
          "fact small(size: u32) -> bool { size < 5 }\n"
          "fn by_let() -> u32 uses { } { let size = 4; size }\n"
          "fn by_arm(o: Opt) -> u32 uses { }\n"
          "{ match o { No => 0, Yes(size) => size } }\n"
          "fn by_all(b: list<Box>) -> bool\n"
          "    requires all size in b :: size.size <= 3\n"
          "    uses { clock.deadline } { true }\n"
          "fn by_call() -> u32 uses { } { let size = size(); size }\n")
d2 = _mod({"lib.hew": SHADOW, "app.hew":
           "use lib { small, by_let, by_call, by_arm, by_all, Opt }\n"
           "fn size() -> u32 uses { } { 1 }\n"
           "fn go() -> u32 uses { }\n"
           "{ if small(3) { by_let() + by_call() + size() } else { 0 } }\n"})
_s = hewmod.load(os.path.join(d2, "app.hew"))
case("a local is not renamed with the declaration it shadows",
     Checker(_s, "app").check() == [], f"{Checker(_s, 'app').check()}")
case("...and the call still reaches the declaration",
     call(Interp(_s, "app"), "by_call", []) == ("ok", 9)
     and call(Interp(_s, "app"), "go", []) == ("ok", 14),
     f"{call(Interp(_s), 'go', [])}")
shutil.rmtree(d2, ignore_errors=True)

# A constructor belongs to its type, so two modules may each have an
# `Other`. They were left bare, and whichever was declared last was both.
VARS = {"a.hew": "type K = | Art(u32) | Other\n"
                 "fn ka(n: u32) -> K uses { } { if n < 1 { Other } else { Art(n) } }\n"
                 "fn va(k: K) -> u32 uses { } { match k { Art(n) => n, Other => 10 } }\n",
        "b.hew": "type R = | Other(u32) | Lead\n"
                 "fn rb() -> R uses { } { Other(7) }\n"
                 "fn vb(r: R) -> u32 uses { } { match r { Other(n) => n, Lead => 20 } }\n"}
d2 = _mod({**VARS, "app.hew":
           "use a { ka, va }\nuse b { R, rb, vb }\n"
           "fn go() -> u32 uses { }\n"
           "{ va(ka(0)) + vb(rb()) + vb(Other(1)) + vb(Lead) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("two modules may have a constructor of the same name",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 38),
     f"{Checker(_v, 'app').check()}")
shutil.rmtree(d2, ignore_errors=True)
d2 = _mod({**VARS, "app.hew":
           "use a { K, ka, va }\nuse b { R, rb, vb }\n"
           "fn go() -> u32 uses { } { va(Other) }\n"})
try:
    hewmod.load(os.path.join(d2, "app.hew")); _why = "loaded"
except hewmod.ModuleError as e:
    _why = str(e)
case("...but one that could be either is refused",
     "constructor of two" in _why, _why)
shutil.rmtree(d2, ignore_errors=True)
d2 = _mod({**VARS, "app.hew":
           "use a { ka, va }\nuse b { rb, vb }\n"
           "fn go() -> u32 uses { } { vb(Other(1)) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("...and one whose type was not imported is nobody's",
     Checker(_v, "app").check() != [])
shutil.rmtree(d2, ignore_errors=True)

# `Short(x)` builds a refined integer in one module and is a sum's in the
# next. The second captured the first.
VARS = {"a.hew": "type Short = i32 where this >= -9, this <= 9\n"
                 "fn sa(n: bool) -> i32 uses { } { Short(if n { 3 } else { 4 }) }\n",
        "b.hew": "type R = | Short | Long(u32)\n"
                 "fn rb(n: u32) -> R uses { } { if n < 1 { Short } else { Long(n) } }\n"
                 "fn vb(r: R) -> i32 uses { } { match r { Short => 20, Long(n) => 30 } }\n"}
d2 = _mod({**VARS, "app.hew":
           "use a { sa }\nuse b { R, rb, vb }\n"
           "fn go() -> i32 uses { }\n"
           "{ sa(true) + vb(rb(0)) + vb(Short) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("a constructor does not capture another module's type",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 43),
     f"{Checker(_v, 'app').check()}")
shutil.rmtree(d2, ignore_errors=True)
d2 = _mod({**VARS, "app.hew":
           "use a { Short, sa }\nuse b { R, rb, vb }\n"
           "fn go() -> i32 uses { } { vb(Short) }\n"})
try:
    hewmod.load(os.path.join(d2, "app.hew")); _why = "loaded"
except hewmod.ModuleError as e:
    _why = str(e)
case("...and a name that could be either is refused",
     "both a constructor" in _why, _why)
shutil.rmtree(d2, ignore_errors=True)

# A name somebody else declares is nobody's until it is imported. It used to
# reach whichever declaration had kept its bare name: `deep` found c's `far`,
# until the root had a `far` of its own and `deep` called that instead.
VARS = {"c.hew": "fn far() -> u32 uses { } { 3 }\n",
        "b.hew": "use c { far }\nfn deep() -> u32 uses { } { far() }\n"}
APP = "use b { deep }\nfn far() -> u32 uses { } { 4 }\n" \
      "fn go() -> u32 uses { } { deep() }\n"
d2 = _mod({**VARS, "app.hew": APP})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("an import is the importer's, whatever the root declares",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 3))
shutil.rmtree(d2, ignore_errors=True)
for _what, _b in (("function", "use c { near }\nfn deep() -> u32 uses { } { far() }\n"),
                  ("type", "use c { near }\nfn deep() -> u32 uses { } { let t: Tiny = near(); t }\n")):
    d2 = _mod({"c.hew": VARS["c.hew"] + "type Tiny = u32 where this <= 9\n"
                        "fn near() -> Tiny uses { } { Tiny(1) }\n",
               "b.hew": _b, "app.hew": APP})
    try:
        hewmod.load(os.path.join(d2, "app.hew")); _why = "loaded"
    except hewmod.ModuleError as e:
        _why = str(e)
    case(f"...and a {_what} not imported is refused",
         "and not imported" in _why, _why)
    shutil.rmtree(d2, ignore_errors=True)

# What a constructor holds is renamed with everything else.
VARS = {"a.hew": "type P = { n: u32 }\nfn pa() -> u32 uses { } { P { n: 1 }.n }\n",
        "b.hew": "type P = { n: u32, k: u32 }\ntype O = | One(P) | None\n"
                 "fn ob() -> O uses { } { One(P { n: 2, k: 3 }) }\n"
                 "fn vb(o: O) -> u32 uses { }\n"
                 "{ match o { One(p) => p.n + p.k, None => 0 } }\n"}
d2 = _mod({**VARS, "app.hew":
           "use a { pa }\nuse b { ob, vb }\n"
           "fn go() -> u32 uses { } { pa() + vb(ob()) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("a constructor's payload follows a type two modules both name",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 6),
     f"{Checker(_v, 'app').check()}")
shutil.rmtree(d2, ignore_errors=True)

# THE property: a dependency adding a declaration must not break a
# consumer. With a wildcard import it would, which is the argument
# against wildcards — the variance law says additions are safe.
open(os.path.join(d, "alpha.hew"), "a", encoding="utf-8").write(
    "\nfact both(b: Budget) -> bool { b.left > 0 }\n")
_x2 = hewmod.load(os.path.join(d, "app.hew"))
case("a dependency adding a name the consumer already uses is NOT breaking",
     Checker(_x2, "app").check() == [], f"{Checker(_x2, 'app').check()}")

for label, frag, files in [
    ("importing two clashing names without renaming", "already bound here",
     {"alpha.hew": ALPHA, "beta.hew": BETA,
      "b.hew": "use alpha { fits }\nuse beta { fits }\n"
               "fn f(n: u32) -> u32 { n }\n"}),
    ("importing something the dependency does not export", "declares no",
     {"alpha.hew": ALPHA,
      "b.hew": "use alpha { nosuch }\nfn f(n: u32) -> u32 { n }\n"}),
    ("a module that does not exist", "no module",
     {"b.hew": "use nowhere { f }\nfn f(n: u32) -> u32 { n }\n"}),
]:
    dd = _mod(files)
    try:
        hewmod.load(os.path.join(dd, "b.hew"))
        case(f"rejected: {label}", False, "accepted")
    except hewmod.ModuleError as e:
        case(f"rejected: {label}", frag in str(e), str(e))
    shutil.rmtree(dd, ignore_errors=True)

case("an empty import list is refused at the parse",
     parse_fails("use alpha { }", "imports nothing"))

# the lock records what you depend on, so a revision's blast radius is
# computable rather than "everything that said `use`"
_lk = hewmod.write_lock(os.path.join(d, "hew.lock"),
                        hewmod.load(os.path.join(d, "app.hew")),
                        None, os.path.join(d, "app.hew"))
case("the lockfile records the dependency edges by name",
     _lk["imports"]["app"]["alpha"] == ["Budget", "fits"]
     and _lk["imports"]["app"]["beta"] == ["Slot", "fits"],
     f"{_lk.get('imports')}")
shutil.rmtree(d, ignore_errors=True)
