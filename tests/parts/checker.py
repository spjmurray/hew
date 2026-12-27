"""The reviews' reproductions, types, grammar, refinements and ownership."""
import os
import sys

from common import ROOT, call, case, deep_stack, ex, expect_static, parse_fails
import hewrun
from hewast import Lit, parse
from hewrun import Checker, Interp, Record

deep_stack()          # as it was when these ran after recurse.hew
# ───────────────────── adversarial review 2 (docs/history/review-02.md)
#
# Eleven findings, two reviewers, one root cause: every decision in the old
# checker failed open. These are the exact reproductions, now rejected.

print("review 2")
for label, frag, src in [
    ("R1  a fact cycle through `ensures`", "a specification is part of a cycle",
     'fact ping(n: u32) -> u32 ensures pong(n) == pong(n) { n }\n'
     'fact pong(n: u32) -> u32 ensures ping(n) == ping(n) { n }\n'
     'fn main(n: u32) -> u32 { ping(n) }'),
    ("R2  a cycle through a type `where`", "a specification is part of a cycle",
     'type T = { a: u32 } where ok(this)\n'
     'fact ok(x: T) -> bool { T { a: 1 }.a == 1 }\n'
     'fn make(v: u32) -> T { T { a: v } }'),

    ("R5  an empty row evaluating a quantifier", "can reach a back-edge",
     'fn probe(xs: list<u32>) -> bool requires all a in xs :: all b in xs :: '
     'a + b >= 0 uses { } fails { } { true }'),
    ("R7  a fallible call with no marker at all",
     "neither declares them nor handles them",
     'fn parse(r: u32) -> u32 fails { Bad when r > 1000 } '
     '{ if r > 1000 { raise Bad } else { r } }\n'
     'fn outer(r: u32) -> u32 uses { } fails { } { parse(r) }'),
    # R8 used to live here: `xs[3]` in specification position was
    # REFUSED outright. That was the wrong rule — it left an author no
    # way to state the ordering property of an array-backed structure,
    # so they stated a weaker one instead. Indexing is allowed now and
    # owes `index < len`, which is checked below rather than banned.
    ("R9  a match arm from an unrelated type", "mixes variants of",
     'type S = | Sat | Unsat | Unknown\ntype C = | Red | Green\n'
     'fn evasive(s: S) -> u32 { match s { Sat => 1, Red => 2 } }'),
    ("R9c a sum's payload taken by field name", "has no names",
     'type S = | P(u32, u32) | Q\n'
     'fn f(s: S) -> u32 { match s { P { a, b } => b, Q => 2 } }'),
    ("R9d a match arm binding more than is carried", "which carries 2",
     'type S = | P(u32, u32) | Q\n'
     'fn f(s: S) -> u32 { match s { P(a, b, c) => a, _ => 2 } }'),
    ("R10a a borrow begins where its argument is evaluated",
     "a later argument of the same call writes `r`",
     'type C = { v: u32 }\ntype R = { c: C }\n'
     'fn fill(r: &mut R) -> u32 uses { } { r = R { c: C { v: 7 } }; 1 }\n'
     'fn add(c: &mut C, n: u32) -> bool uses { } { c.v = n; true }\n'
     'fn f(r: &mut R) -> bool uses { } { add(r.c, fill(r)) }'),
    ("R10b two elements of a list that could be one", "Two live borrows",
     'type C = { v: u32 }\n'
     'fn both(a: &mut C, b: &mut C) -> bool uses { } { a.v = 1; b.v = 2; true }\n'
     'fn f(xs: &mut list<C>, i: u32) -> bool requires i < len(xs), len(xs) > 0 '
     'uses { } { both(xs[0], xs[i]) }'),
    ("R10c an element and the list it is in", "Two live borrows",
     'type C = { v: u32 }\n'
     'fn both(a: &mut C, b: list<C>) -> bool uses { } { a.v = 1; true }\n'
     'fn f(xs: &mut list<C>) -> bool requires len(xs) > 0 '
     'uses { } { both(xs[0], xs) }'),
    ("R10d an index that writes while it is lent", "Bind the index first",
     'type C = { v: u32 }\nfn inc(n: &mut u32) -> u32 uses { } { n = 0; 0 }\n'
     'fn one1(a: &mut C) -> bool uses { } { a.v = 1; true }\n'
     'fn f(xs: &mut list<C>, i: u32) -> bool requires len(xs) > 0 '
     'uses { } { one1(xs[inc(i)]) }'),
    ("R9b a match arm naming no variant at all", "is not a variant of any type",
     'type S = | Sat | Unsat\nfn f(s: S) -> u32 { match s { Nonesuch => 1 } }'),
    ("R10 `min` over a list is partial; only the 2-arity form is total",
     "it takes exactly 2, which is the form that is total",
     'fn f(xs: list<u32>) -> u32 requires min(xs) >= 0 { 1 }'),
    ("R11 a `when` reading the body's locals", "is not in scope there",
     'fn sneaky(x: u32) -> u32 fails { Boom when hidden > 100 } '
     '{ let hidden = x * 1000; raise Boom }'),
    ("R11b an undefined name in a `requires`", "is not in scope there",
     'fn f(n: u32) -> u32 requires nosuchthing > 0 { n }'),
    ("    a match inside a fact is exhaustiveness-checked",
     "non-exhaustive match",
     'type S = | Sat | Unsat\nfact classify(s: S) -> u32 { match s { Sat => 1 } }'),
    ("    a fact calling another with the wrong arity", "arguments; it takes",
     'fact g(a: u32, b: u32) -> u32 { a + b }\nfact f(a: u32) -> u32 { g(a) }'),
]:
    errs = Checker(parse(src, "<r>"), "<r>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")


# The mechanisms that make the above stay fixed, rather than the fixes.
print("fail-closed mechanisms")
case("`?` is gone: every call is row-checked, marked or not",
     parse_fails("fn f(n: u32) -> u32 { g(n)? }", "`?` was deleted"))
case("a list is a value: no in-place mutators",
     all(b not in hewrun.BUILTINS for b in ("push", "pop", "set_at", "truncate", "at")))
case("assigning through `[]` is refused",
     "cannot assign through" in call(
         Interp(parse("type B = { xs: list<u32> }\n"
                      "fn f(b: B) -> bool { b.xs[0] = 1; true }", "<ix>"), "<ix>"),
         "f", [Record("B", {"xs": [9]})])[1])

# specification position is an ALLOW-list: an unrecognised construct is
# refused rather than permitted by omission. This is what stopped `Index`.
from hewrun import SPEC_ALLOWED, SPEC_KINDS, Region                # noqa: E402
import hewast                                                      # noqa: E402
ast_nodes = {n for n in vars(hewast).values()
             if isinstance(n, type) and hasattr(n, "__dataclass_fields__")
             and "line" in getattr(n, "__dataclass_fields__", {})
             and n.__name__ not in ("TypeRef", "TypeDecl", "FnDecl", "EffectDecl",
                                    "FailVariant", "Tok", "UseDecl")}
refused = {n.__name__ for n in ast_nodes if not issubclass(n, SPEC_ALLOWED)}
case("every node type is either allowed in a specification or refused",
     refused == {"Assign", "While", "Raise", "Try", "Within", "Task",
                 "Hold", "Serve"},
     f"{sorted(refused)}")

# and the region enumeration refuses to run if a clause it does not
# classify could hold code — which is what stopped `decreases` becoming a
# silent eighth specification position when it was added.
d = parse("fn f(n: u32) -> u32 { n }", "<drift>")
d[0].surprise = parse("fn g(n: u32) -> u32 { n }", "<x>")[0].body
c = Checker(d, "<drift>")
case("a new clause holding code fails the checker until it is classified",
     any("does not classify" in e for e in c.check()), f"{c.errors}")


# S7. Only records were refined, so `where false` on a sum admitted
# every value in silence.
d = parse("type Res = | Ok(u32) | Err(u32) where false\n"
          "fn f(v: u32) -> Res { Ok(v) }", "<s7>")
k, v = call(Interp(d, "<s7>"), "f", [5])
case("S7  a sum type's `where` is evaluated too",
     k == "error" and "refinement violated" in v, f"{k} {v}")

# S3 + S5. A field write re-runs the record's `where`. The graph had no
# edge for it, so a quantified refinement was reachable from a function
# declaring `uses { }` — and from a discharge, which then re-entered
# itself.
for label, frag, src in [
    ("S5  a field write reaching a quantified `where`", "can reach a back-edge",
     'type Buf = { n: u32, xs: list<u32> } where all i in xs :: all j in xs :: i + j >= 0\n'
     'fn bump(b: &mut Buf, v: u32) -> u32 uses { } { b.n = v }'),

    ("S9  a match arm naming another arm's binder", "is not in scope there",
     'type Res = | Ok(u32) | Err(u32)\n'
     'fact pick(r: Res) -> u32 { match r { Ok(a) => a, Err(b) => a } }\n'
     'fn use_it(r: Res) -> u32 requires pick(r) > 0 { 1 }'),
]:
    errs = Checker(parse(src, "<s>"), "<s>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# the anti-drift assertion now looks inside tuples and covers effects
from hewast import TypeDecl as _TD                                 # noqa: E402
d = parse("type T = { a: u32 }", "<t>")
d[0].sneaky = [("A", Lit(1, 3))]
c = Checker(d, "<t>")
case("code hidden in a tuple is still caught by the drift assertion",
     any("does not classify" in e for e in c.check()), f"{c.errors}")


# ── the two lexer/checker defects the batch question surfaced
case("a `while` with no `decreases` is refused: a loop is a back-edge",
     any("declares no `decreases`" in e for e in Checker(
         parse("fn f(x: u32) -> u32 uses { clock.deadline } "
               "{ let r = x; while r > 1 { r = r / 2 }; r }", "<w>"), "<w>").check()))
case("a bounded convergence loop is accepted",
     Checker(parse("fn f(x: u32, k: u32) -> u32 uses { clock.deadline } "
                   "{ let r = x; let n = k; while r > 1 && n > 0 invariant n <= k "
                   "decreases n { r = r / 2; n = n - 1 }; r }", "<w2>"), "<w2>").check() == [])
case("`0.5` is an f64, and not a field access",
     any("returns u32 but its body has type f64" in e for e in Checker(
         parse("fn f() -> u32 uses { } { 0.5 }", "<f>"), "<f>").check()))
_c = Checker(parse("fn f(b: bool) -> i8 uses { } { if b { -128 } else { 127 } }",
                   "<least>"), "<least>")
case("the least number of a type can be written",
     _c.check() == [] and {o.result.kind for o in __import__("hewvc").verify(
         _c, workers=1)} <= {"PROVED"})
_c = Checker(parse("fn f() -> i8 uses { } { -129 }", "<less>"), "<less>")
case("and one less than it cannot",
     _c.check() == [] and "REFUTED" in {o.result.kind for o in __import__(
         "hewvc").verify(_c, workers=1)})
case("`x.5` is refused as a field name",
     parse_fails("fn f(x: u32) -> u32 { x.5 }", "is not a field name"))

# ─────────────────────────────────────────────── the type checker
#
# Parameter and field types were parsed and ignored. Everything hew
# checked was checked syntactically over NAMES, which blocked the static
# half of a specification, verification conditions, and two compromises
# the reviews forced.

_HOSTS = ("type In = { k: u32 }\n"
          "linear type Card = { n: u32, kept: In } discharged_by close\n"
          "fn open() -> Card\nfn close(c: Card) -> bool\n")
print("types")
for label, frag, src in [
    ("a field that only the host may write", "only a function with no body",
     _HOSTS + "fn f() -> bool { let c = open(); c.n = 9; close(c) }"),
    ("the same, further in", "only a function with no body",
     _HOSTS + "fn f() -> bool { let c = open(); c.kept.k = 9; close(c) }"),
    ("lending part of what the host keeps", "only a function with no body",
     _HOSTS + "fn g(i: &mut In) -> bool { i.k = 9; true }\n"
     "fn f() -> bool { let c = open(); g(c.kept); close(c) }"),
    ("making what only the host makes", "only the host can",
     _HOSTS + "fn f() -> bool "
     "{ close(Card { n: 1, kept: In { k: 1 } }) }"),
    ("a bare `list` is a hole", "needs its element type written",
     'fn f(xs: list) -> u32 { len(xs) }'),
    ("a missing return type", "declares no return type",
     'fn f(n: u32) { n }'),
    ("an unknown type name", "no such type 'Widget'",
     'fn f(w: Widget) -> u32 { 1 }'),
    ("a bool where an integer is wanted", "`+` wants integers, not bool",
     'fn f(a: u32, b: bool) -> u32 { a + b }'),
    ("comparing a string with an integer", "cannot compare",
     'fn f(s: string, n: u32) -> bool { s == n }'),
    ("narrowing without a cast", "expected u8",
     'fn g(x: u8) -> u8 { x }\nfn f(n: u32) -> u8 { g(n) }'),
    ("a field that does not exist", "has no field",
     'type T = { a: u32 }\nfn f(t: T) -> u32 { t.b }'),
    ("a record built short of its fields", "is built without",
     'type T = { a: u32, b: u32 }\nfn f() -> T { T { a: 1 } }'),
    ("a body whose type is not the return type", "but its body has type",
     'fn f(n: u32) -> bool { n }'),
    ("indexing something that is not a list", "cannot be indexed",
     'fn f(n: u32) -> u32 { n[0] }'),
    ("quantifying over a non-collection", "quantifies over a list or set",
     'fn f(n: u32) -> bool uses { clock.deadline } { all x in n :: x > 0 }'),
    ("`in` against a non-collection", "wants a list or set",
     'fn f(a: u32, b: u32) -> bool { a in b }'),
    ("an `if` whose branches disagree", "do not agree",
     'fn f(c: bool) -> u32 { if c { 1 } else { true } }'),
    ("...and says so of an assignment", "end both with `true`",
     'fn f(c: bool) -> bool { let x = 1; if c { x = 2 } else { true }; c }'),
    ("a widening that is written out", "`let n: u64 = x;`",
     'fn f(n: u32) -> u64 { u64(n) }'),
    ("a number where a refined one is wanted", "write `Side(..)`",
     'type Side = u32 where this <= 9\n'
     'fn g(s: Side) -> bool { true }\nfn f() -> bool { g(4) }'),
    ("a number of the other sign", "declare `type T = i64 where ..`",
     'fn g(s: i64) -> bool { true }\nfn f(n: u32) -> bool { g(n) }'),
    ("a `requires` that is not a bool", "must be bool",
     'fn f(n: u32) -> u32 requires n { n }'),
    ("an undeclared call: the trusted surface must be in the source",
     "is not declared", 'fn f(n: u32) -> u32 { mystery(n) }'),
    ("a wrong-arity call", "argument(s), given",
     'fn g(a: u32, b: u32) -> u32 { a }\nfn f(n: u32) -> u32 { g(n) }'),
    ("a variant constructed without its payload", "must be constructed with one",
     'type S = | Ok(u32) | No\nfn f() -> S { Ok }'),
    ("moving out of a borrow of a linear type", "expected",
     'linear type L = { n: u32 } discharged_by drop\n'
     'fn drop(l: L) -> bool { true }\n'
     'fn take(l: L) -> bool { drop(l) }\n'
     'fn f(l: &mut L) -> bool { take(l) }'),
    ("a tuple written with one element", "at least two element types",
     'fn f(s: set<tuple<u32>>) -> u32 { 1 }'),
]:
    errs = Checker(parse(src, "<ty>"), "<ty>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

for label, src in [
    ("integer widening is implicit",
     'fn g(x: u32) -> u32 { x }\nfn f(n: u8) -> u32 { g(n) }'),
    ("an integer literal takes the width it is used at",
     'fn f(p: u8) -> bool { p <= 32 }'),
    ("lending something you own",
     'type T = { a: u32 }\nfn g(t: &mut T) -> u32 { t.a = 1 }\n'
     'fn f(t: T) -> u32 { g(t) }'),
    ("an alias stands for its base",
     'type Port = u32\nfn g(x: u32) -> u32 { x }\nfn f(p: Port) -> u32 { g(p) }'),
    ("`the` has the element type, not bool",
     'fact only(xs: list<u32>) -> u32 { the x in xs :: x > 0 }'),
    ("a host function declared with a signature and no body",
     'type S = { n: u32 }\nfn probe(s: S) -> u32\n'
     'fn f(s: S) -> u32 { probe(s) }'),
]:
    case(f"accepted: {label}",
         Checker(parse(src, "<ty>"), "<ty>").check() == [],
         f"{Checker(parse(src, chr(60)+chr(116)+chr(121)+chr(62))).check() if False else Checker(parse(src, 2*chr(60))).check()}")

# What types bought, beyond catching mistakes: the two compromises the
# adversarial reviews forced because the target's type was unknowable.
src = """
type Hot = { n: u32, xs: list<u32> } where all i in xs :: all j in xs :: i + j >= 0
type Cold = { m: u32 } where m <= 10
fn touch_cold(c: &mut Cold, v: u32) -> u32 uses { } { c.m = v }
fn touch_hot(h: &mut Hot, v: u32) -> u32 uses { clock.deadline } { h.n = v }
"""
c = Checker(parse(src, "<edge>"), "<edge>")
case("a field write edges to the one type it re-checks", c.check() == [], f"{c.errors}")
g = c.graph()
case("...not to every refined type in the program",
     sorted(g["touch_cold"]) == ["type Cold"] and sorted(g["touch_hot"]) == ["type Hot"],
     f"{sorted(g['touch_cold'])} {sorted(g['touch_hot'])}")
case("...so a write to an unquantified type needs no deadline",
     c.reaches_backedge()["touch_cold"] is False and
     c.reaches_backedge()["touch_hot"] is True)

src = """
linear type Socket = { fd: u32 } discharged_by close
type Conn = { s: Socket, id: u32 }
type Pool = { c: Conn, n: u32 }
fn close(s: Socket) -> bool uses { store.put } { true }
fn serve(p: Pool) -> u32 uses { } { p.n }
"""
c = Checker(parse(src, "<nest>"), "<nest>")
errs = c.check()
case("a linear value two fields deep is found statically",
     "Socket" in c.linear_types_owned_by(c.fns["serve"]),
     f"{c.linear_types_owned_by(c.fns['serve'])}")
case("...and its discharge's effects land in the owner's row",
     any("owns a Socket, whose discharge close uses" in e for e in errs), f"{errs}")

# ───────────────────────── the grammar document matches the parser
#
# A grammar nobody checks is prose. These assert that docs/GRAMMAR.md and
# the parser agree on the alphabet, so the document cannot drift.

print("grammar")
import re                                                          # noqa: E402
G = open(os.path.join(ROOT, "docs", "GRAMMAR.md"), encoding="utf-8").read()

kw_block = G.split("### Keywords")[1].split("```")[1]
documented_kw = set(kw_block.split())
case("every keyword the lexer knows is in the grammar document",
     hewast.KEYWORDS <= documented_kw,
     f"undocumented: {sorted(hewast.KEYWORDS - documented_kw)}")
case("the document invents no keyword the lexer lacks",
     documented_kw <= hewast.KEYWORDS,
     f"not in the lexer: {sorted(documented_kw - hewast.KEYWORDS)}")

doc_ops = set()
for row in G.split("loosest to tightest")[1].split("Prefix")[0].split("\n"):
    for m in re.finditer(r"`([^`]+)`", row):
        doc_ops.add(m.group(1).replace("\\", ""))
parser_ops = {o for ops, _ in hewast.BINPREC for o in ops}
case("every binary operator is documented at its precedence",
     parser_ops <= doc_ops, f"undocumented: {sorted(parser_ops - doc_ops)}")
case("the operator table has one row per distinct precedence level",
     len([r for r in G.split("loosest to tightest")[1].split("Prefix")[0].split("\n")
          if r.startswith("| ") and "---" not in r and "level" not in r])
     == len({lvl for _, lvl in hewast.BINPREC}),
     f"{len({lvl for _, lvl in hewast.BINPREC})} distinct levels")

# the grammar's production names should cover the parser's methods
prods = {m.group(1) for m in re.finditer(r"^([a-z][a-z-]*)\s*=", G, re.M)}
case("the grammar has productions for the declaration forms",
     {"program", "decl", "type-decl", "fn-decl", "effect-decl", "block",
      "stmt", "expr", "primary", "quantifier", "type-ref"} <= prods,
     f"{sorted(prods)}")

# and the refusals it documents are real
case("the grammar's `?` claim is true", parse_fails(
     "fn f(n: u32) -> u32 { g(n)? }", "`?` was deleted"))
case("the grammar's float claim is true", parse_fails(
     "fn f() -> f32 { 0.5g }", "0.5g is not a number"))
case("the grammar's clause-order claim is true", parse_fails(
     "fn f(n: u32) -> u32 uses { } requires n > 0 { n }", "out of order"))
case("the grammar's record-literal-in-condition claim is true",
     Checker(parse("type S = | A | B\nfn f(s: S) -> u32 "
                   "{ if s == A { 1 } else { 2 } }", "<rl>"), "<rl>").check() == [])

# ───────────────── the keystone: can the row drive lowering? (chan.hew)
#
# DESIGN section 11 claims coroutine lowering is driven by the effect
# row, and says that if it cannot be, the execution model is back to Go's
# growable stacks. tools/lowering.py answers it against running code.

print("chan.hew — the lowering keystone")
expect_static("chan.hew", [])
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lowering                                                    # noqa: E402

a = lowering.analyse(ex("chan.hew"))
case("H1 the row never under-approximates: everything that can suspend is coloured",
     a["reaches"] - a["coloured"] == set(), f"{sorted(a['reaches'] - a['coloured'])}")
case("H2 and it does not over-approximate here either",
     a["coloured"] - a["reaches"] == set(), f"{sorted(a['coloured'] - a['reaches'])}")
case("H3 a recursive suspendable function has no static frame bound",
     a["unsized"] == {"drain"}, f"{sorted(a['unsized'])}")
case("H4 the row beats a body-only analysis: `refuse` suspends at a point "
     "its body never names",
     a["reaches"] - a["syn_reaches"] == {"refuse"},
     f"{sorted(a['reaches'] - a['syn_reaches'])}")
# H5 is now a decision, not a gap (DESIGN section 14): a monomorphic call
# graph is what makes every check exact, and row polymorphism would put
# approximation back into the one property that tested positive.
case("there is no arrow type, by decision: the call graph stays monomorphic",
     "FAILS" in lowering.h5())
for src in ["fn apply(f: fn(u32) -> u32, x: u32) -> u32 { f(x) }",
            "fn hof(f: fn() -> bool) -> bool { f() }"]:
    case("a function type is refused at the parse",
         parse_fails(src, "expected") or parse_fails(src, "unexpected"),
         f"{src}")

# over the corpus, not just the purpose-written file
import glob                                                        # noqa: E402
rs = [lowering.analyse(p) for p in sorted(glob.glob(os.path.join(ROOT, "examples", "*.hew")))
      if os.path.basename(p) not in ("fact.hew", "recurse.hew")]
case("H1 holds across the whole corpus",
     all(r["reaches"] <= r["coloured"] for r in rs),
     f"{[(r['path'], sorted(r['reaches'] - r['coloured'])) for r in rs if r['reaches'] - r['coloured']]}")
case("the corpus is 60+ functions, so that is not a one-file result",
     sum(len(r["fns"]) for r in rs) >= 60, f"{sum(len(r['fns']) for r in rs)}")

# ──────────────────────── refinement types are enforced (the discipline)
#
# `type Prefix = u8 where this <= 32` used to accept 200. Three separate
# causes, each of which is pinned here: `unalias` resolved the
# declaration away so `assignable(u8, Prefix)` was true; a scalar has no
# literal, so nothing checked it at construction; and the prover treated
# a refinement cast as the identity, so a cast could never be refuted.
#
# The rule the language settled on: a refinement is checked where a
# value of that type is CONSTRUCTED, and nowhere else — the same place a
# record's `where` is checked, which is its literal.

print("refinements")

REFINE = """
type Prefix = u8 where this <= 32

fn raw_in(x: u8) -> Prefix
    uses { }
{
    x
}
"""
d = parse(REFINE, "<refine>")
case("a raw value may not acquire a refinement implicitly",
     any("Prefix" in e and "u8" in e for e in Checker(d, "<refine>").check()))

REFINE_OUT = """
type Prefix = u8 where this <= 32

fn loosen(p: Prefix) -> u8
    uses { }
{
    p
}
"""
d = parse(REFINE_OUT, "<refine2>")
case("forgetting a refinement stays implicit — a Prefix IS a u8",
     Checker(d, "<refine2>").check() == [])

REFINE_CTOR = """
type Prefix = u8 where this <= 32

fn mk(x: u8) -> Prefix
    uses { }
{
    Prefix(x)
}
"""
d = parse(REFINE_CTOR, "<refine3>")
case("construction is the way in, and it checks",
     Checker(d, "<refine3>").check() == [])
it = Interp(d, "<refine3>")
case("construction refuses a value outside the refinement",
     call(it, "mk", [200])[0] == "error"
     and call(it, "mk", [32]) == ("ok", 32))

c3 = Checker(d, "<refine3>")
c3.check()
case("construction is an edge in the call graph, not an invisible check",
     "type Prefix" in c3.graph().get("mk", set()))

# ───────────────────────────────── static ownership (hewborrow.py)
#
# Linearity was tracked at run time: a flag on the record and a check at
# frame exit. For a language whose author may be adversarial, that is a
# test away from being missed. hew makes the static version far smaller
# than Rust's problem: there are no reference VALUES, so a borrow lives
# exactly one call and there are no lifetimes to infer.

print("ownership")
_P = ("linear type Socket = { fd: u32 } discharged_by close\n"
      "fn close(s: Socket) -> u32 { s.fd }\n")
_C = "type C = { n: u32 }\n"

for label, src in [
    ("a double move", _P + "fn f(s: Socket) -> u32 { close(s) + close(s) }"),
    ("a use after move", _P + "fn f(s: Socket) -> u32 { let n = close(s); s.fd }"),
    ("a linear value never consumed", _P + "fn f(s: Socket, n: u32) -> u32 { n }"),
    ("consumed on one branch only",
     _P + "fn f(s: Socket, c: bool) -> u32 { if c { close(s) } else { 0 } }"),
    ("two `&mut` to the same place in one call",
     _C + "fn g(a: &mut C, b: &mut C) -> u32 { a.n }\nfn f(c: C) -> u32 { g(c, c) }"),
    ("a move and a `&mut` of the same place in one call",
     _C + "fn g(a: C, b: &mut C) -> u32 { b.n }\nfn f(c: C) -> u32 { g(c, c) }"),
    ("returning a reference, with no lifetimes to scope it",
     _C + "fn f(c: &mut C) -> &mut C { c }"),
    ("moving out of a loop body",
     _P + "fn f(s: Socket, n: u32) -> u32 uses { clock.deadline } "
          "{ let i = 0; let r = 0; while i < n invariant i <= n "
          "decreases n - i { r = close(s); i = i + 1 }; r }"),
    ("a double move through a field path",
     _P + "type Conn = { s: Socket, id: u32 }\n"
          "fn f(k: Conn) -> u32 { close(k.s) + close(k.s) }"),
    ("use after being stored into a record",
     _P + "type Conn = { s: Socket, id: u32 }\n"
          "fn f(s: Socket) -> u32 { let k = Conn { s: s, id: 1 }; s.fd }"),
]:
    errs = Checker(parse(src, "<bw>"), "<bw>").check()
    case(f"rejected: {label}", bool(errs), "accepted")

# What a raise carries was never looked at, so it could be anything or
# nothing, and whoever caught it bound a name to what was not there.
for label, ty, sent, says in [
    ("nothing where something is owed", "u32", "", "carries ['at']"),
    ("a field by another name", "u32", "{ to: 1 }", "carries ['at']"),
    ("a field twice", "u32", "{ at: 1, at: 2 }", "carries ['at']"),
    ("a field of another type", "u32", "{ at: true }", "expected u32"),
    ("a name that is nowhere", "u32", "{ at: nosuch }", "not in scope"),
    ("a number never shown to be small", "Low", "{ at: 200 }", "expected Low"),
    ("just what it says", "u32", "{ at: n }", None),
    ("a number shown to be small", "Low", "{ at: Low(3) }", None),
]:
    errs = Checker(parse(
        "type Low = u32 where this <= 9\n"
        f"fn g(n: u32) -> u32 fails {{ Bad {{ at: {ty} }} when true }} "
        f"{{ raise Bad {sent} }}", "<rz>"), "<rz>").check()
    case(f"{'rejected' if says else 'accepted'}: raising with {label}",
         any(says in e for e in errs) if says else errs == [], f"{errs}")

# Every value has one receiver, wherever it was made. Only parameters were
# followed once, so each of these was accepted; and what each says is part of
# it, since a program may be refused for something else.
_Q = _P + ("fn open(n: u32) -> Socket { Socket { fd: n } }\n"
           "fn peek(s: &Socket) -> u32 { s.fd }\n"
           "fn may(n: u32) -> u32 fails { No when n > 3 } "
           "{ if n > 3 { raise No } else { n } }\n"
           "fn both(s: Socket, n: u32) -> u32 { close(s) + 0 * n }\n"
           "type Conn = { s: Socket, id: u32 }\n"
           "type Got = | None | Some(Socket)\n"
           "type Bag = { xs: list<Socket> }\n")
for label, src, says in [
    ("a field read is not the whole consumed",
     "fn f(s: Socket) -> u32 { s.fd }", "without consuming"),
    ("a field passed on is not either",
     "fn f(s: Socket) -> u32 { may2(s.fd) }\nfn may2(n: u32) -> u32 { n }",
     "without consuming"),
    ("a local never consumed", "fn f() -> u32 { let s = open(1); 2 }",
     "without consuming"),
    ("a local that is a record holding one",
     "fn f() -> u32 { let k = Conn { s: open(1), id: 2 }; k.id }",
     "without consuming"),
    ("a local consumed twice",
     "fn f() -> u32 { let s = open(1); let n = close(s); n + close(s) }",
     "was moved"),
    ("a local consumed on one branch only",
     "fn f(c: bool) -> u32 { let s = open(1); if c { close(s) } else { 0 } }",
     "on at least one path"),
    ("one consumed only if the left of `&&` holds",
     "fn f(c: bool) -> bool { let s = open(1); c && close(s) == 1 }",
     "on at least one path"),
    ("one left in an inner block",
     "fn f() -> u32 { let n = { let s = open(1); s.fd }; n }",
     "without consuming"),
    ("one made and dropped", "fn f() -> u32 { open(1); 2 }", "drops it"),
    ("one made and only looked at", "fn f() -> u32 { peek(open(1)) }",
     "drops it"),
    ("one made for a field of it", "fn f() -> u32 { open(1).fd }", "drops it"),
    ("one written over",
     "fn f() -> u32 { let s = open(1); s = open(2); close(s) }",
     "writes over"),
    ("one lent, written over",
     "fn f(s: &mut Socket) -> u32 { s = open(2); 1 }", "writes over"),
    ("one lent, inside a record, moved out",
     "fn f(k: &mut Conn) -> u32 { close(k.s) }", "only lent"),
    ("used under its old name after being bound to another",
     "fn f() -> u32 { let s = open(1); let t = s; close(t) + s.fd }",
     "was moved"),
    ("made in a loop and left there",
     "fn f(n: u32) -> u32 uses { clock.deadline } { let i = 0; while i < n "
     "invariant i <= n decreases n - i { let s = open(i); i = i + 1 }; i }",
     "without consuming"),
    ("a sum that holds one, never matched",
     "fn f(g: Got) -> u32 { 1 }", "without consuming"),
    ("a piece of a sum, bound and left",
     "fn f(g: Got) -> u32 { match g { None => 0, Some(s) => s.fd } }",
     "without consuming"),
    ("a sum taken apart by an arm that names nothing",
     "fn f() -> u32 { match Some(open(1)) { _ => 0 } }", "does not name"),
    ("a list that holds one, dropped",
     "fn f() -> u32 { let xs = [open(1)]; len(xs) }", "without consuming"),
    ("one copied out of a list",
     "fn f(b: &Bag) -> u32 requires len(b.xs) > 0 { close(b.xs[0]) }",
     "out of the middle"),
    ("lent and given in one call",
     "fn g(a: &Socket, b: Socket) -> u32 { close(b) + a.fd }\n"
     "fn f(s: Socket) -> u32 { g(s, s) }", "the same place"),
    ("raised with one inside",
     "fn f(s: Socket) -> u32 fails { Bad { s: Socket } when true } "
     "{ raise Bad { s: s } }", "raises Bad"),
    ("an error caught while one is held",
     "fn f(n: u32) -> u32 { let r = { let s = open(1); let m = may(n); "
     "close(s) + m } else { No => 0 }; r }", "still holding"),
    ("an error caught before the call that would have consumed it",
     "fn f(n: u32) -> u32 { let r = both(open(1), may(n)) else "
     "{ No => 0 }; r }", "still holding"),
    ("a deadline caught while one is held",
     "fn f(n: u32) -> u32 uses { clock.deadline } { within n "
     "{ let s = open(1); let m = peek(s); close(s) + 0 * m } else { 0 } }",
     "still holding"),
]:
    errs = Checker(parse(_Q + src, "<bw>"), "<bw>").check()
    case(f"rejected: {label}", any(says in e for e in errs), f"{errs}")

for label, src in [
    ("a local consumed", "fn f() -> u32 { let s = open(1); close(s) }"),
    ("one consumed where it is made", "fn f() -> u32 { close(open(1)) }"),
    ("a field read, and then the whole consumed",
     "fn f() -> u32 { let s = open(1); let n = s.fd; close(s) + 0 * n }"),
    ("lent, and then consumed",
     "fn f() -> u32 { let s = open(1); let n = peek(s); close(s) + 0 * n }"),
    ("consumed, and the name used again for another",
     "fn f() -> u32 { let s = open(1); close(s); s = open(2); close(s) }"),
    ("consumed in the loop that makes it",
     "fn f(n: u32) -> u32 uses { clock.deadline } { let i = 0; while i < n "
     "invariant i <= n decreases n - i { let s = open(i); close(s); "
     "i = i + 1 }; i }"),
    ("a sum taken apart, each arm answering for its own",
     "fn f(g: Got) -> u32 { match g { None => 0, Some(s) => close(s) } }"),
    ("taken out of a record, and the rest of it read",
     "fn f(k: Conn) -> u32 { let s = k.s; close(s) + 0 * k.id }"),
    ("handed on inside a sum", "fn f() -> Got { Some(open(1)) }"),
    ("an error caught, once it is somebody else's",
     "fn g(s: Socket, n: u32) -> u32 fails { No when n > 3 } "
     "{ let m = may(n); close(s) + 0 * m }\n"
     "fn f(n: u32) -> u32 { let s = open(1); let r = g(s, n) else "
     "{ No => 0 }; r }"),
    ("a deadline caught, with nothing held where one can fall",
     "fn f(n: u32) -> u32 uses { clock.deadline } { within n "
     "{ let s = open(1); close(s) } else { 0 } }"),
    ("an error on the way out of the function, which releases it",
     "fn f(n: u32) -> u32 fails { No when n > 3 } { let s = open(1); "
     "let m = may(n); close(s) + 0 * m }"),
]:
    errs = Checker(parse(_Q + src, "<bw>"), "<bw>").check()
    case(f"accepted: {label}", errs == [], f"{errs}")

for label, src in [
    ("consumed exactly once", _P + "fn f(s: Socket) -> u32 { close(s) }"),
    ("the discharge itself, which owes nobody anything further", _P),
    ("two `&mut` to disjoint fields",
     "type C = { a: u32, b: u32 }\ntype D = { x: C, y: C }\n"
     "fn g(p: &mut C, q: &mut C) -> u32 { p.a }\nfn f(d: D) -> u32 { g(d.x, d.y) }"),
    ("consumed on every branch",
     _P + "fn f(s: Socket, c: bool) -> u32 { if c { close(s) } else { close(s) } }"),
    ("handed on by being returned", _P + "fn f(s: Socket) -> Socket { s }"),
    ("returned from a branch",
     _P + "fn f(s: Socket, c: bool) -> Socket { if c { s } else { s } }"),
    ("two shared borrows of the same place",
     _C + "fn g(a: &C, b: &C) -> u32 { a.n }\nfn f(c: C) -> u32 { g(c, c) }"),
    ("a body that raises: there is no normal exit to have consumed on",
     _P + "fn f(s: Socket) -> u32 fails { No when true } { raise No }"),
]:
    errs = Checker(parse(src, "<bw>"), "<bw>").check()
    case(f"accepted: {label}", errs == [], f"{errs}")

# the three-state lattice: `maybe` exists because the two rules want
# opposite answers at a join, and collapsing it either way loses an error
import hewborrow                                                   # noqa: E402
case("`maybe` is its own state",
     hewborrow.BorrowChecker(Checker(parse(_P, "<l>"), "<l>")).join(
         [{("s",): "live"}, {("s",): "moved"}]) == {("s",): "maybe"})
case("a diverged branch is dropped from the join, not merged",
     hewborrow.BorrowChecker(Checker(parse(_P, "<l>"), "<l>")).join(
         [{("s",): "live"}, {("s",): "moved", hewborrow.DIVERGED: True}])
     == {("s",): "live"})

# A word of the language that names something is said to be one, where it is.
for _at, _src in (
        ("a variable", "fn f() -> u32 {\nlet one = 3; one }"),
        ("a parameter", "fn f(x: u32,\ncount: u32) -> u32 { count }"),
        ("a function", "\nfn all() -> u32 { 3 }")):
    try:
        parse(_src, "<w>")
        case(f"{_at} called by a word of the language is refused", False)
    except Exception as e:
        case(f"{_at} called by a word of the language is refused",
             str(e).startswith("<w>:2: `") and "is a word of" in str(e), str(e))
parse("type P = { count: u32 } fn f(p: P) -> u32 { p.count }", "<w>")
