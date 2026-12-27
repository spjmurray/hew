"""`hold`, transactions, `together` and `make_room`, by the checker."""

from common import case
from programs import HELD_TX
from hewast import ParseError, parse
from hewrun import Checker

# What is held, by a `hold`: who may have it, and what may be known of it.
import hewvc                                                       # noqa: E402
HELD = """type A = { n: u32 } where n <= 100
type B = { n: u32 }
linear type T = { n: u32 } discharged_by end
fn end(t: T) -> bool uses { } { true }
fn a0(n: u32) -> A uses { } { A { n: n % 100 } }
fn b0(n: u32) -> B uses { } { B { n: n } }
fn t0(n: u32) -> T uses { } { T { n: n } }
fn num(n: u32) -> u32 uses { } { n }
fn odd(n: u32) -> B uses { } fails { Odd when n % 2 == 1 } { if n % 2 == 1 { raise Odd } else { B { n: n } } }
fn add(a: &mut A, k: u32) -> u32 ensures a.n == k % 100, result <= 100 uses { } { a.n = k % 100; a.n }
fn look(a: &A) -> u32 ensures result == a.n uses { } { a.n }
fn need(a: &mut A) -> u32 requires a.n == 5 uses { } { 1 }
fn two(a: &mut A, b: &mut B) -> u32 uses { } { a.n + b.n % 7 }
fn give(a: &mut A, x: &mut u32) -> u32 uses { } { x = 1; a.n }
fn may(a: &mut A) -> u32 uses { } fails { Odd when true } { raise Odd }
fn tget(t: &mut T) -> u32 uses { } { t.n }
"""
_H = "hold { a = a0(n), b = b0(n) } "


def _held(body, row="uses { held.ask }"):
    return f"fn go(n: u32) -> u32 {row} {{ {body} }}"


for _what, _src, _frag in (
        ("asked", _held(_H + "add(a, 3) + look(a)"), None),
        ("asked, and discharged at the end",
         _held("hold { t = t0(n) } tget(t)"), None),
        ("asked by tasks", _held("hold { a = a0(n) } together { x = by(a, 1), "
         "y = by(a, 2) } x + y") + " fn by(a: held<A>, k: u32) -> u32 "
         "ensures result <= 100 uses { held.ask } { add(a, k) }", None),
        ("asked and not said so", _held(_H + "add(a, 3)", "uses { }"),
         "without `uses { held.ask }`"),
        ("begun by no call", _held("hold { a = n + 1 } n"), "is a call of a"),
        ("no record", _held("hold { a = num(n) } n"), "keeps a record"),
        ("begun by what can fail", _held("hold { a = odd(n) } n"),
         "nobody to handle that"),
        ("two at once", _held(_H + "two(a, b)"), "wait for one with the other"),
        ("lent beside the asker's own",
         _held(_H + "let x = n; give(a, x)"), "other memory"),
        ("asked what can fail", _held(_H + "may(a)"), "Return what went wrong"),
        ("read by nobody's leave", _held(_H + "a.n"), "is not a record"),
        ("written by nobody's leave", _held(_H + "a.n = 3; 1"),
         "is not a record"),
        ("given away", "fn eat(a: A) -> u32 uses { } { a.n } "
         + _held(_H + "eat(a)"), "expected A"),
        ("returned", "fn r(n: u32) -> held<A> uses { } { hold { a = a0(n) } a }",
         "returns what is held"),
        ("in a record", "type Z = { a: held<A> }", "may outlive that"),
        ("in a list", "fn z(xs: list<held<A>>) -> u32 uses { } { 1 }",
         "inside something else"),
        ("begun in a loop", _held("let i = 0; while i < 3 invariant i <= 3 "
         "decreases 3 - i { hold { a = a0(i) } i = i + 1 } 1",
         "uses { held.ask, clock.deadline }"), "each time round"),
        ("waited for in a circle", "fn ab(a: &mut A, b: held<B>) -> u32 uses "
         "{ held.ask } { bb(b) } fn ba(b: &mut B, a: held<A>) -> u32 uses { "
         "held.ask } { add(a, 1) } fn bb(b: &mut B) -> u32 uses { } { 1 } "
         + _held(_H + "ab(a, b) % 9 + ba(b, a) % 9"), "wait in a circle"),
        ("waited for by its own beginning", "fn b1(b: held<A>) -> B uses { "
         "held.ask } { B { n: add(b, 1) } } fn ab(a: &mut A, b: held<B>) -> "
         "u32 uses { held.ask } { bb(b) } fn bb(b: &mut B) -> u32 uses { } "
         "{ 1 } " + _held("hold { a = a0(n) } hold { b = b1(a) } ab(a, b)"),
         "wait in a circle"),
        ("in a contract", "fn c(a: held<A>) -> u32 requires a.n > 1 uses { } "
         "{ 1 }", "is not a record")):
    try:
        _e = Checker(parse(HELD + _src, "<x>"), "<x>").check()
    except ParseError as _x:
        _e = [str(_x)]
    case(f"held: {_what}", any(_frag in x for x in _e) if _frag else not _e,
         f"{_e}")
for _what, _src, _ok in (
        ("a call's promise of its answer",
         _held(_H + "let x = add(a, 3); x", "ensures result <= 100 uses { held.ask }"), True),
        ("what its type says", _held(_H + "let x = look(a); x",
         "ensures result <= 100 uses { held.ask }"), True),
        ("that nobody asked between", _held(
            _H + "add(a, 3); look(a)", "ensures result == 3 uses { held.ask }"), False),
        ("that it is as it began", "fn bl(b: &B) -> u32 ensures result == b.n "
         "uses { } { b.n } " + _held("hold { b = b0(5) } bl(b)",
                                     "ensures result == 5 uses { held.ask }"), False),
        ("what a call needs of it", _held(_H + "add(a, 5); need(a)"), False)):
    _c = Checker(parse(HELD + _src, "<x>"), "<x>")
    assert _c.check() == [], _c.errors
    _ks = {o.result.kind for o in hewvc.verify(_c, {"go"})}
    case(f"held, and proved: {_what}: {_ok}",
         _ks == {"PROVED"} if _ok else "REFUTED" in _ks, f"{_ks}")

for _what, _was, _now, _frag in (
        ("ended on every path", "", "", None),
        ("never committed", "        commit(c, t);\n", "", "without consuming"),
        ("left open on one path", "{ rollback(c, t); false }", "{ false }",
         "without consuming"),
        ("over two questions", "{ if transfer(db, n, work) { 1 } else { 0 } }",
         "{ let t = begin(db); commit(db, t); 1 }", "has to be discharged")):
    assert _was in HELD_TX
    _src = HELD_TX.replace(
        "use io { Byte, write }", "type Byte = { b: u8 }\nfn write(xs: "
        "list<Byte>, a: u32, b: u32) -> bool uses { io.write }")
    _e = Checker(parse(_src.replace(_was, _now) if _was else _src, "<x>"),
                 "<x>").check()
    case(f"a transaction, {_what}",
         any(_frag in x for x in _e) if _frag else not _e, f"{_e}")


# A `together`: it can make no odds which task runs first.
TASKS = """effect io { put(n: u32) -> u32 }
linear type Tok = { n: u32 } discharged_by drop_tok
fn drop_tok(t: Tok) -> u32 uses { } { t.n }
fn sq(n: u32) -> u32 uses { } { n % 7 }
fn wr(n: &mut u32) -> u32 uses { } { n = 3; n }
fn pr(n: u32) -> u32 uses { io.put } { io.put(n) }
fn bad(n: u32) -> u32 uses { } fails { Odd when n % 2 == 1 } { if n % 2 == 1 { raise Odd } else { n } }
fn mk(n: u32) -> Tok uses { } { Tok { n: n } }
"""
for _what, _body, _frag in (
        ("two, and an else", "{ together { a = sq(n), b = sq(3) else { 2 } } a + b }",
         None),
        ("one that writes", "{ let k = n; together { a = wr(k), b = sq(k) } a + b }",
         "writes what it is lent"),
        ("one with an effect", "{ together { a = pr(n), b = pr(2) } a + b }",
         "which task would do so first"),
        ("one that can fail", "{ together { a = bad(2) } a }", "can fail with"),
        ("one that gives what must be discharged",
         "{ together { a = mk(2) } drop_tok(a) }", "has to be discharged"),
        ("a builtin", "{ let xs = [n]; together { a = len(xs) } a }",
         "is a call of a function"),
        ("no call", "{ together { a = n + 1 } a }", "is a call of a function"),
        ("one that is given another's answer",
         "{ together { a = sq(n), b = sq(a) } b }", "another task's answer"),
        ("an argument that writes",
         "{ let k = n; together { a = sq(k), b = sq(wr(k)) } a + b }",
         "writes to a name"),
        ("an else that writes", "{ let k = n; together { a = sq(k) "
         "else { k = 5; 1 }, b = sq(k) } a + b }", "writes to a name"),
        ("an else of another type",
         "{ together { a = sq(n) else { true } } a }", "must agree"),
        ("two of one name", "{ together { a = sq(n), a = sq(3) } a }",
         "are both 'a'"),
        ("none", "{ together { } n }", "nothing in it")):
    try:
        _e = Checker(parse(TASKS + "fn f(n: u32) -> u32 uses { io.put } " + _body,
                           "<x>"), "<x>").check()
    except ParseError as _x:
        _e = [str(_x)]
    case(f"together: {_what}", any(_frag in x for x in _e) if _frag else not _e,
         f"{_e}")

# Being told there is room is worth one append and not two, and nobody is
# promised it.
for _src, _ok in (
        ("fn f(xs: list<u32>) -> list<u32> uses { } "
         "{ if make_room(xs, 1) { append(xs, 1) } else { xs } }", True),
        ("fn f(xs: list<u32>) -> list<u32> uses { } "
         "{ if make_room(xs, 1) { append(append(xs, 1), 2) } else { xs } }",
         False),
        ("fn f(xs: list<u32>) -> bool ensures result uses { } "
         "{ make_room(xs, 1) }", False)):
    _c = Checker(parse(_src, "<x>"), "<x>")
    _e = _c.check()
    import hewvc as _vc
    _r = {o.result.kind for o in _vc.verify(_c)} if not _e else {"static"}
    case(f"make_room: {'proved' if _ok else 'refuted'}: {_src[27:80]}",
         (_r <= {"PROVED"}) == _ok and "static" not in _r, f"{_e} {_r}")
