"""The first examples: what is refused, and what the interpreter does."""

from common import call, case, expect_static, load
import hewrun
from hewast import parse
from hewrun import Checker, HewError, Interp, Record, Variant

# ───────────────────────────────────────────────────────────── cidr

print("cidr.hew")
expect_static("cidr.hew", [])
d, _, p = load("cidr.hew")
it = Interp(d, p)


def cidr(b, pre):
    return it.check_refinement("Cidr", Record("Cidr", {"base": b, "prefix": pre}), 0)


pool = cidr(0x0A000000, 8)
k, v = call(it, "allocate", [pool, [cidr(0x0A000000, 24), cidr(0x0A000100, 24)], 24])
case("allocate returns 10.0.2.0/24",
     k == "ok" and v.fields["base"] == 0x0A000200 and v.fields["prefix"] == 24, f"{k} {v}")
k, v = call(it, "allocate", [pool, [cidr(0x0A000000, 8)], 8])
case("exhausted pool raises Exhausted", (k, v) == ("raised", "Exhausted"), f"{k} {v}")
try:
    cidr(0x0A000001, 8)
    case("un-normalised Cidr rejected by refinement", False, "accepted")
except HewError as e:
    case("un-normalised Cidr rejected by refinement", "refinement violated" in str(e))
k, v = call(it, "allocate", [pool, [], 4])
case("want < pool.prefix rejected by precondition",
     k == "error" and "precondition failed" in v, f"{k} {v}")

# ───────────────────────────────────────────────────────────── identity

print("identity.hew")
expect_static("identity.hew", [
    "sneaky calls create_group",
    "`requires false` in vacuous",
    "Forbidden in unreachable_arm is unreachable",
])
d, _, p = load("identity.hew")
it = Interp(d, p)
it.install("authority.store", lambda acl, g: True)
it.install("kube.write", lambda what: True)
org_admin = Record("Acl", {"org": {("O", "identity:groups")}, "proj": set()})
proj_admin = Record("Acl", {"org": set(), "proj": {("O", "P", "identity:groups")}})
k, v = call(it, "create_group", [org_admin, "O", "identity:groups"])
case("create_group allowed for an org admin", (k, v) == ("ok", True), f"{k} {v}")
k, v = call(it, "create_group", [proj_admin, "O", "identity:groups"])
case("create_group refused for a project-only admin",
     k == "error" and "precondition failed" in v, f"{k} {v}")

# ───────────────────────────────────────────────────────────── errors

print("errors.hew")
expect_static("errors.hew", [("leaky calls reserve, which can raise ['Exhausted']",
                              "neither declares them nor handles them")])
d, _, p = load("errors.hew")
it = Interp(d, p)
for fn, args, want in [
    ("handle_propagating", [10, 100], ("ok", 90)),
    ("handle_propagating", [2000, 100], ("raised", "Malformed")),
    ("handle_propagating", [500, 100], ("raised", "Exhausted")),
    ("handle_narrowing", [2000, 100], ("ok", 100)),
    ("handle_narrowing", [500, 100], ("raised", "Exhausted")),
    ("boundary", [2000, 100], ("ok", 100)),
    ("boundary", [500, 100], ("ok", 0)),
]:
    got = call(it, fn, args)
    case(f"{fn}{tuple(args)} -> {want}", got == want, f"got {got}")

# ───────────────────────────────────────────────────────────── loops

print("loop.hew")
expect_static("loop.hew", [])
d, _, p = load("loop.hew")
it = Interp(d, p)
for n in (0, 1, 10, 100):
    got = call(it, "sum_to", [n])
    case(f"sum_to({n})", got == ("ok", n * (n + 1) // 2), f"got {got}")
case("search stops at found", call(it, "search", [0, 50, 7]) == ("ok", 7))
case("search stops at budget", call(it, "search", [0, 50, 999]) == ("ok", 50))
k, v = call(it, "broken", [5])
case("non-falling decreases rejected", k == "error" and "did not fall" in v, f"{k} {v}")

# ───────────────────────────────────────────────────────────── match

print("match.hew")
expect_static("match.hew", [("non-exhaustive match in partial", "GaveUp")])
d, _, p = load("match.hew")
it = Interp(d, p)
for var, want in [(Variant("Sat", {}), 100), (Variant("Unit", {"_0": 7}), 7),
                  (Variant("Conflict", {}), 0)]:
    case(f"describe({var.name})", call(it, "describe", [var]) == ("ok", want))

# ───────────────────────────────────────────────────────────── cdcl fragment

print("cdcl.hew")
expect_static("cdcl.hew", [])

# ───────────────────────────────────────────────────────────── dpll

print("dpll.hew")
expect_static("dpll.hew", [])
d, _, p = load("dpll.hew")
it = Interp(d, p)

NONE = 4294967295


def _lookup(trail, v):
    for code in trail:
        if code // 2 == v:
            return 0 if code % 2 else 1
    return 2


def _lv(trail, v, neg):
    a = _lookup(trail, v)
    return 2 if a == 2 else (1 - a if neg else a)


def _first_unit(s):
    for c in s.fields["clauses"]:
        vals = [_lv(s.fields["trail"], x.fields["v"], x.fields["neg"]) for x in c]
        if 1 in vals:
            continue
        if vals.count(2) == 1:
            x = c[vals.index(2)]
            return x.fields["v"] * 2 + (1 if x.fields["neg"] else 0)
    return NONE


def _first_unassigned(s):
    for v in range(s.fields["nvars"]):
        if _lookup(s.fields["trail"], v) == 2:
            return v
    return NONE


# Two of the original four are gone: `lookup` and `unassigned_lit` are now
# written in hew (dpll.hew, `assigned` and `clause_status`), because `the`
# can name the witness that `one` asserts. The two that remain are
# order-dependent — "the first such" is not a property, it is a traversal —
# and stay host code until hew can take a list apart.
HOST = {"first_unit": _first_unit, "first_unassigned": _first_unassigned}
for _n, _f in HOST.items():
    it.provide(_n, _f)
case("host prelude is down to two helpers from four, and is declared "
     "in the source rather than injected as builtins",
     set(HOST) == {"first_unit", "first_unassigned"}
     and not (set(HOST) & set(hewrun.BUILTINS)))


def L(v, neg):
    return Record("Lit", {"v": v, "neg": neg})


def solver(n, cs, limit=50):
    return it.check_refinement("Solver", Record("Solver", {
        "nvars": n, "clauses": cs, "trail": [], "decisions": 0, "limit": limit}), 0)


def brute(n, cs):
    for m in range(1 << n):
        if all(any(((m >> x.fields["v"]) & 1) != x.fields["neg"] for x in c) for c in cs):
            return True
    return False


for label, n, cs in [
    ("unit propagation only", 2, [[L(0, False)], [L(0, True), L(1, False)]]),
    ("immediate conflict", 1, [[L(0, False)], [L(0, True)]]),
    ("needs a decision", 2, [[L(0, False), L(1, False)], [L(0, True), L(1, False)]]),
]:
    s = solver(n, cs)
    k, _ = call(it, "solve", [s])
    got_sat = k == "ok"
    case(f"dpll: {label} agrees with brute force", got_sat == brute(n, cs),
         f"hew said {'SAT' if got_sat else 'UNSAT'}")

# ───────────────────────────────────────────────── linearity (inline source)

print("linearity")
src = """
linear type Socket = { fd: u32 } discharged_by close
type Box = { n: u32 }
fn close(s: Socket) -> u32 { s.fd }
fn peek(b: Box) -> u32 { b.n }
fn double_close(s: Socket) -> u32 { close(s) + close(s) }
fn double_peek(b: Box) -> u32 { peek(b) + peek(b) }
"""
it = Interp(parse(src, "<linear>"), "<linear>")
k, v = call(it, "double_close", [Record("Socket", {"fd": 3})])
case("linear value used twice is rejected", k == "error" and "moved" in v, f"{k} {v}")
case("plain value used twice is copied", call(it, "double_peek", [Record("Box", {"n": 21})]) == ("ok", 42))


# ────────────────────────────────── specification position (fact.hew)

print("fact.hew")
expect_static("fact.hew", [
    # the two exploits the adversarial review reproduced against running code
    ("a `requires` on exploit_effect_in_requires", "performs the effect"),
    ("a `requires` on exploit_mutation_in_requires", "calls `fn bump`"),
    # a fact body is specification position too
    ("the body of fact calls_a_fn", "calls `fn bump`"),
    ("the body of fact assigns", "read-only"),
    ("fact takes_mut takes c by `&mut`",),
    ("the body of fact performs_an_effect", "performs the effect"),
    ("the body of fact divides", "not a non-zero literal"),
    ("a specification is part of a cycle", "ping -> pong -> ping"),
    ("the body of fact loops", "`while` loop"),
    ("the body of fact raises", "A specification is total"),
])

# The clauses a fact may not declare are refused at the parse, with the
# reason. A parse error is the right place: there is no such declaration.
from hewast import ParseError                                      # noqa: E402

for clause, frag in [("requires x > 0", "would make it partial"),
                     ("uses { kube.write }", "performs no effects"),
                     ("fails { Nope when true }", "cannot fail"),
                     ("budget 10", "no run time of its own")]:
    try:
        parse(f"fact f(x: u32) -> bool {clause} {{ true }}", "<c>")
        case(f"fact declaring `{clause.split()[0]}` is refused", False, "parsed")
    except ParseError as e:
        case(f"fact declaring `{clause.split()[0]}` is refused",
             "declares `ensures` and nothing else" in str(e) and frag in str(e),
             str(e))

try:
    parse("fact f(x: u32) -> bool", "<c>")
    case("a fact with no body is refused", False, "parsed")
except ParseError as e:
    case("a fact with no body is refused", "is a definition, not a declaration" in str(e))

# A name given twice in one list: whichever was kept, the other was gone
# without a word. The proof and the program did agree on which.
for label, frag, src in [
    ("a type", "type N is declared twice",
     "type N = u32 where this <= 5\ntype N = u32 where this <= 500"),
    ("a function", "fn f is declared twice",
     "fn f() -> u8 uses { } { 1 }\nfn f() -> u8 uses { } { 2 }"),
    ("a parameter", "f takes 'a' twice", "fn f(a: u8, a: u8) -> u8 uses { } { a }"),
    ("a field", "type R has the field 'a' twice", "type R = { a: u8, a: u8 }"),
    ("a value for a field", "f gives R the field 'a' twice",
     "type R = { a: u8 }\nfn f() -> R uses { } { R { a: 1, a: 2 } }"),
    ("a variant", "type A has the variant 'X' twice", "type A = | X | X | Y"),
    ("a variant of two types", "X is a variant of both A and B",
     "type A = | X | Y\ntype B = | X | Z"),
    ("an arm", "f has an arm for 'X' twice",
     "type A = | X | Y\nfn f(a: A) -> u8 uses { } { match a { X => 1, X => 2, Y => 3 } }"),
    ("what an arm unpacks", "f unpacks T into 'a' twice",
     "type P = | T(u8, u8)\nfn f(p: P) -> u8 uses { } { match p { T(a, a) => a } }"),
]:
    _e = Checker(parse(src, "<s>"), "<s>").check()
    case(f"{label} given twice is refused", any(frag in e for e in _e), f"{_e[:2]}")
case("a name may be used again where it is another list",
     not Checker(parse("type R = { a: u8 }\ntype Q = { a: u8 }\n"
                       "type P = | T(u8, u8) | V(u8)\n"
                       "fn f(p: P) -> u8 uses { } { match p { T(_, _) => 0, V(a) => a } }\n"
                       "fn g(a: u8) -> u8 uses { } { a }", "<s>"), "<s>").check())

case("a fact shadowing a builtin is refused",
     any("shadows a builtin" in e for e in
         Checker(parse("fact len(x: u32) -> u32 { x }", "<s>"), "<s>").check()))

# ── the same rules, reached indirectly. fact.hew has the direct forms;
#    a rule like this leaks through indirection, not through the obvious case.
for label, frag, src in [
    ("effect inside a quantifier predicate in a requires", "performs the effect",
     'effect kube { write(w: string) -> bool }\ntype T = { xs: list<u32> }\n'
     'fn f(t: T) -> bool requires all x in t.xs :: kube.write("q") uses { } { true }'),
    ("effect inside a type `where`", "the `where` on type T performs the effect",
     'effect kube { write(w: string) -> bool }\ntype T = { n: u32 } where kube.write("w")\n'
     'fn f(t: T) -> u32 { t.n }'),
    ("fact -> fact -> fn, one hop of indirection", "the body of fact mid calls `fn bump`",
     'type C = { n: u32 }\nfn bump(c: &mut C) -> bool { c.n = c.n + 1; true }\n'
     'fact mid(c: C) -> bool { bump(c) }\nfact outer(c: C) -> bool { mid(c) }\n'
     'fn g(c: C) -> u32 requires outer(c) { c.n }'),
    ("fact cycle hidden inside a quantifier predicate", "a specification is part of a cycle: a -> b -> a",
     'fact a(xs: list<u32>) -> bool { all x in xs :: b(xs) }\nfact b(xs: list<u32>) -> bool { a(xs) }'),
    ("effect in a loop `decreases`", "a loop `decreases` in f performs the effect",
     'effect kube { write(w: string) -> u32 }\n'
     'fn f(n: u32) -> u32 uses { clock.deadline, kube.write }\n'
     '{ let i = 0; while i < n decreases kube.write("d") { i = i + 1 }; i }'),
    ("a mutating builtin in a fact", "calls push, which is neither a fact",
     'fact grow(xs: list<u32>) -> bool { push(xs, 1) }'),
    ("effect in an effect operation's own requires", "the `requires` on db.put performs the effect",
     'effect kube { write(w: string) -> bool }\n'
     'effect db { put(k: string) -> bool requires kube.write(k) }'),
    ("assignment through an index target in a fact", "assigns. A specification is read-only",
     'fact poke(xs: list<u32>) -> bool { xs[0] = 1; true }'),
]:
    errs = Checker(parse(src, "<x>"), "<x>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# ── `the`: the elimination form for `one`
src = """
fact only_even(xs: list<u32>) -> u32 { the x in xs :: x % 2 == 0 }
fn pick(xs: list<u32>) -> u32 ensures result == only_even(xs) { only_even(xs) }
"""
d = parse(src, "<the>")
case("`the` parses and a fn may call a fact",
     [e for e in Checker(d, "<the>").check() if "back-edge" not in e] == [],
     f"{Checker(d, chr(60)+chr(116)+chr(104)+chr(101)+chr(62)).check()}")
it = Interp(d, "<the>")
case("`the` names the unique witness", call(it, "pick", [[1, 4, 7]]) == ("ok", 4))
k, v = call(it, "pick", [[1, 4, 6]])
case("`the` with two witnesses is a well-definedness failure",
     k == "error" and "not well defined" in v and "2 of 3" in v, f"{k} {v}")
k, v = call(it, "pick", [[1, 3]])
case("`the` with no witness is a well-definedness failure",
     k == "error" and "0 of 2" in v, f"{k} {v}")

# ── a fact observes a linear value without consuming it
src = """
linear type Socket = { fd: u32 } discharged_by close
fact is_open(s: Socket) -> bool { s.fd > 0 }
fn close(s: Socket) -> u32 { s.fd }
fn use_twice(s: Socket) -> u32 requires is_open(s) ensures is_open(s) { close(s) }
"""
d = parse(src, "<lin>")
case("a fact over a linear value passes the checker",
     Checker(d, "<lin>").check() == [])
case("stating a property about a linear value does not consume it",
     call(Interp(d, "<lin>"), "use_twice", [Record("Socket", {"fd": 3})]) == ("ok", 3))
