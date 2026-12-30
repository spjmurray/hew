"""Compiled as interpreted; depth of stack."""
import os
import re
import resource
import subprocess
import sys
import tempfile

from common import ROOT, case
import fuzzc
import hewc
from hewast import parse
from hewrun import HewError, Interp

with tempfile.TemporaryDirectory() as _t:
    # A lookalike beside the program is found first, and is not trusted.
    with open(os.path.join(_t, "io.hew"), "w") as _f:
        _f.write(open(os.path.join(ROOT, "std", "io.hew")).read())
    with open(os.path.join(_t, "u.hew"), "w") as _f:
        _f.write("use io { Byte, read }\nfn main() -> u8 uses { io.read } "
                 "{ let x: list<Byte> = []; read(x, 9); 0 }")
    try:
        hewc.compile_c(os.path.join(_t, "u.hew"), "main")
        case("a lookalike of a standard module is not trusted", False)
    except hewc.Refused as e:
        case("a lookalike of a standard module is not trusted",
             "no body" in str(e), str(e))

    # Assigning to a whole `&mut` parameter reaches the caller, whatever it
    # holds and wherever it was lent from.
    _src = """type C = { v: u32 }
type H = { xs: list<C>, n: u32 }
fn push(o: &mut list<C>, n: u32) -> bool uses { }
{ o = append(o, C { v: n }); true }
fn setr(o: &mut C, n: u32) -> bool uses { } { o = C { v: n }; true }
fn setn(o: &mut u32, n: u32) -> bool uses { } { o = n; true }
fn go(n: u32) -> H uses { }
{ let h = H { xs: [C { v: 0 }], n: 0 };
  push(h.xs, n); setr(h.xs[0], n); setn(h.n, n); h }"""
    _r = Interp(parse(_src, "lend.hew"), "lend.hew").call("go", [7])
    case("a whole `&mut` parameter can be assigned",
         str(_r) == "H {xs: [C {v: 7}, C {v: 7}], n: 7}", str(_r))

    with open(os.path.join(_t, "n.hew"), "w") as _f:
        _f.write("type Any = u32 where this >= 0\n"
                 "fn f(x: u64) -> u32 uses { } { Any(x) }")
    _d = parse(open(_f.name).read(), _f.name)
    try:
        Interp(_d, _f.name).call("f", [5000000000])
        case("narrowing traps when the value does not fit", False, "ran")
    except HewError as e:
        case("narrowing traps when the value does not fit",
             "does not fit" in str(e), str(e))

    for _req, _ok in (("", False), ("requires len(xs) < 4294967295 ", True)):
        with open(os.path.join(_t, "a.hew"), "w") as _f:
            _f.write("type C = { v: u32 }\nfn f(xs: &mut list<C>) -> bool "
                     f"{_req}uses {{ }} {{ xs = append(xs, C {{ v: 0 }}); true }}")
        _g = subprocess.run([sys.executable, os.path.join(
            ROOT, "interpreter", "hew.py"), "check", _f.name], text=True,
            capture_output=True)
        case(f"append owes room: {'bounded' if _ok else 'unbounded'}",
             (_g.returncode == 0) == _ok
             and ("room to append" in _g.stdout) != _ok, _g.stdout)

    # Proved, then run both ways, compiled under the sanitisers.
    for _label, _src, _args in [
        # What goes in is of the list as it was, not as the first one left it.
        ("an append inside an append", """type C = { v: u32 }
type L = { ys: list<C>, k: u32 }
type H = { xs: list<C>, ls: list<L>, ns: list<u32>, n: u32 }

fn f(n: u32) -> H uses { }
{
    let h = H { xs: [C { v: n }], ls: [L { ys: [C { v: 5 }], k: 1 }], ns: [n], n: 0 };
    h.xs = append(append(append(h.xs, C { v: len(h.xs) }), h.xs[0]), C { v: len(h.xs) });
    h.ns = append(append(h.ns, len(h.ns)), 7);
    h.ls = append(append(h.ls, h.ls[0]), L { ys: h.xs, k: len(h.ls) });
    h.ls[0].ys = append(append(h.ls[0].ys, C { v: 8 }), h.ls[0].ys[0]);
    h
}""", [[3]]),
        ("a quantifier as a condition", """type P = { a: u32, b: list<u32> }
fn made(n: u32) -> list<P> uses { clock.deadline }
{ let out: list<P> = [];
  let i: u32 = 0;
  while i < n && i < 9
    invariant i <= 9, len(out) == i
    decreases 9 - i
  { out = append(out, P { a: i, b: [i, 3, 4] }); i = i + 1 };
  out }
fn below(xs: list<P>, n: u32) -> list<P>
  requires all x in xs :: x.a < n
  uses { clock.deadline } { xs }
fn f(n: u32) -> u32 uses { clock.deadline }
{ let xs = made(n);
  let none: list<P> = [];
  let some = if all x in xs :: x.a < 5 { below(xs, 5) } else { none };
  let i: u32 = 0;
  while i < 20 && !(any x in made(i) :: x.a == 6)
    invariant i <= 20
    decreases 20 - i
  { i = i + 1 };
  let b0: u32 = if len(some) > 0 { 1 } else { 0 };
  let b1: u32 = if all k in 0 .. len(xs) :: xs[k].a == k { 2 } else { 0 };
  let b2: u32 = if any x in xs :: any y in x.b :: y == 5 { 4 } else { 0 };
  let b3: u32 = if i == 7 { 8 } else { 0 };
  let b4: u32 = if all x in none :: false { 16 } else { 0 };
  let b5: u32 = if any x in none :: true { 32 } else { 0 };
  let b6: u32 = if any k in 2 .. n :: k == 3 { 64 } else { 0 };
  b0 | b1 | b2 | b3 | b4 | b5 | b6 }
""", [(0,), (3,), (7,)]),
        ("sums and `match`", """type C = { v: u32 }
type In = | A(u32) | B(C, i32) | Z
type S = | P(C, list<u32>, bool) | Q | R(In, list<In>)
type H = { s: S, i: In, all: list<S> }
fn pick(n: u32, xs: list<u32>) -> S uses { }
{ if n == 0 { P(C { v: n }, xs, n > 2) } else { if n == 1 { Q } else {
  R(B(C { v: 7 }, 1), [A(1), Z, B(C { v: n }, -9)]) } } }
fn poke(s: &mut S, k: u32) -> u32 uses { }
{ let was = s; s = P(C { v: k }, [k, k], false);
  match was { P(c, xs, b) => len(xs), Q => 100,
              R(a, l) => match a { A(n) => n, B(c, i) => c.v, _ => 0 } } }
fn f(n: u32) -> H requires n < 9 uses { }
{ let xs: list<u32> = [1, n];
  let h = H { s: pick(n, xs), i: Z, all: [Q, pick(n, xs)] };
  let s = h.s;
  match s { P(c, ys, b) => { c.v = 9; ys = xs; s = P(c, ys, !b) },
            Q => { s = Q }, R(i, l) => { s = P(C { v: 3 }, xs, true) } };
  let q = poke(h.all[1], n);
  h.i = match h.i { Z => B(C { v: q }, 3), _ => Z }; h.s = s; h }""",
         ([0], [1], [2])),
        ("a tree", """type Tree = | Leaf | Node(Tree, u32, Tree)
type Pair = { a: Tree, b: Tree }
fn top(t: Tree) -> u32 uses { }
{ match t { Leaf => 0, Node(l, v, r) => match l { Leaf => v, Node(a, w, b) => w } } }
fn grow(t: &mut Tree, k: u32) -> u32 uses { }
{ t = Node(t, k, Leaf); let u = t; t = Node(u, k, u); top(u) }
fn f(n: u32) -> Pair uses { clock.deadline }
{ let t = Leaf; let i: u32 = 0;
  while i < 3 invariant i <= 3 decreases 3 - i { t = Node(Leaf, i, t); i = i + 1 };
  let u = t; let q = grow(t, n); let p = Pair { a: t, b: u };
  match t { Leaf => 0, Node(l, v, r) => { p.b = l; t = r; v } };
  p.a = Node(p.a, q, p.b);
  p.a = match p.a { Leaf => t, Node(l, v, r) => Node(r, top(t), l) }; p }""",
         ([9],)),
        ("a type inside itself through a record and a list",
         """type J = | Null | Num(u32) | Arr(list<J>) | Obj(list<KV>) | Two(P2)
type KV = { k: u32, v: J, xs: list<u32> }
type P2 = { l: J, r: J }
fn f(n: u32) -> J uses { clock.deadline }
{ let xs: list<J> = [Null, Num(n)]; let j = Arr(xs);
  let ns: list<u32> = [n, 2]; let i: u32 = 0;
  while i < 3 invariant i <= 3, len(xs) == i + 2 decreases 3 - i
  { xs = append(xs, j);
    j = Two(P2 { l: Arr(xs), r: Obj([KV { k: i, v: j, xs: ns }]) }); i = i + 1 };
  let k = j; match k { Two(p) => { p.l = Null; j = p.r; 0 }, _ => 1 };
  Two(P2 { l: j, r: k }) }""", ([4],)),
        ("recursion, alone and in pairs",
         """type T = | Leaf | Node(T, u32, T)
type R = { a: T, b: T, c: list<bool> }
fn make(d: u32) -> T decreases d uses { clock.deadline }
{ if d == 0 { Leaf } else { let l = make(d - 1); Node(l, d, make(d - 1)) } }
fn flip(t: T, d: u32) -> T decreases d uses { clock.deadline }
{ if d == 0 { t } else { match t { Leaf => Leaf,
  Node(l, v, r) => Node(flip(r, d - 1), v, flip(l, d - 1)) } } }
fn put(t: &mut T, d: u32) -> bool decreases d uses { clock.deadline }
{ if d == 0 { false } else { match t {
  Leaf => { t = Node(Leaf, d, Leaf); true },
  Node(l, v, r) => { let k = put(l, d - 1); t = Node(l, v, r); k } } } }
fn even(n: u32) -> bool decreases n uses { clock.deadline }
{ if n == 0 { true } else { odd(n - 1) } }
fn odd(n: u32) -> bool decreases n uses { clock.deadline }
{ if n == 0 { false } else { even(n - 1) } }
fn f(n: u32) -> R uses { clock.deadline }
{ let t = make(3); let u = flip(t, 2); let k = put(u, 5);
  R { a: t, b: u, c: [k, even(n), odd(n)] } }""", ([4], [5])),
        ("an argument that is given, and one that is still wanted",
         """type G = { xs: list<u32>, ys: list<u32>, n: u32 }
type R = { a: G, b: G, c: G, d: u32 }
fn on(g: G) -> G uses { }
{ let r = g; r.n = g.n % 100 + 1; r.xs = [g.n, r.n, len(g.xs)]; r }
fn both(g: G) -> G uses { }
{ let r = g; r.xs = [r.n]; r.ys = g.xs; r }
fn pick(g: G, h: G, k: bool) -> G uses { } { if k { g } else { h } }
fn f(n: u32) -> R requires n < 50 uses { }
{ let g = G { xs: [n], ys: [n, 9], n: n }; let a = on(g); let b = both(g);
  let c = pick(on(on(b)), pick(a, b, n > 4), n > 3); g = both(g);
  R { a: pick(g, g, true), b: a, c: c, d: len(g.ys) % 100 + len(b.xs) % 100 } }""", ([3], [4], [5])),
        ("the lowest value, and what is left of it by -1",
         """type R = { a: i64, b: i64, c: i32 }
fn f(x: i64, y: i64, z: i32) -> R requires y != 0, z != 0 uses { }
{ R { a: x % y, b: if y == -1 { 0 } else { x / y }, c: z % z } }""",
         ([-9223372036854775808, -1, -1], [-9223372036854775808, 3, -2147483648], [-7, -1, 5])),
        ("division and comparing at the ends of a type",
         """type R = { a: i64, b: i64, c: i64, d: i32, e: bool, f: bool, g: i64, h: bool }
fn f(x: i64, y: i64, u: u32, w: u64) -> R
    requires y != 0, y >= -9, y <= 9, u > 0, x > -9223372036854775807, x < 9000000000000000000 uses { }
{ let v: i32 = -7; let one_: i64 = x;
  R { a: x / y, b: x % y, c: x / 3, d: v / 2, e: x < -7, f: u > 4294967290, g: one_ % -4, h: w > 18446744073709551600 } }""",
         ([-9223372036854775806, -1, 3, 18446744073709551610], [-7, 2, 4294967295, 5],
          [8999999999999999999, -3, 1, 8999999999999999999])),
    ]:
        _p, _b = os.path.join(_t, "b.hew"), os.path.join(_t, "b")
        with open(_p, "w") as _f:
            _f.write(_src)
        hewc.build(_p, "f", _b, fuzzc.SAN)
        for _a in _args:
            _want = f"f({', '.join(map(str, _a))}) = " \
                    f"{Interp(parse(_src, _p), _p).call('f', list(_a))}\n"
            _g = subprocess.run([_b, *map(str, _a)], text=True,
                                capture_output=True)
            case(f"compiled as interpreted: {_label} {_a}",
                 _g.stdout == _want and not _g.returncode,
                 f"want {_want}got  {_g.stdout}{_g.stderr[:900]}")

    # A list that is a field is grown where it is, by one or by two.
    for _add in ("append(h.xs, 1)", "append(append(h.xs, 1), len(h.xs))"):
        with open(_p, "w") as _f:
            _f.write("type H = { xs: list<u32> }\nfn on(h: &mut H) -> bool "
                     "requires len(h.xs) < 9 uses { } "
                     f"{{ h.xs = {_add}; true }}\nfn f(n: u32) -> u32 uses {{ }} "
                     "{ let h = H { xs: [n] }; on(h); len(h.xs) }")
        _gd, _gc = hewc.program(_p)
        _c = hewc.emit(_gd, _gc, _p, "f")
        _c = _c[_c.index("_on("):]
        case(f"compiled: no copy for `h.xs = {_add}`",
             not re.search(r"\w+_copy\(", _c), _c)

    # What is copied, by the C. `on` may take what `f` gives it, and must not
    # take what `f` still wants.
    for _more, _copies in (("n", 0), ("len(g.xs)", 1)):
        with open(_p, "w") as _f:
            _f.write(f"""type G = {{ xs: list<u32>, n: u32 }}
fn on(g: G) -> G uses {{ }} {{ let r = g; r.n = 7; r }}
fn f(n: u32) -> u32 requires n < 100 uses {{ }}
{{ let g = G {{ xs: [n], n: n }}; let h = on(g); let k = {_more}; h.n % 9 + len(h.xs) % 9 + k % 9 }}""")
        _gd, _gc = hewc.program(_p)
        _c = hewc.emit(_gd, _gc, _p, "f")
        _c = _c[_c.index("_on("):]
        _n = len(re.findall(r"\w+_copy\(", _c))
        case(f"compiled: {_copies} copies where `{_more}` is wanted after", _n == _copies, f"{_n}\n{_c}")

    # A million deep, on half a megabyte of stack. A dead value that
    # is copied, not moved, makes this quadratic, and it times out.
    _p, _b = os.path.join(_t, "deep.hew"), os.path.join(_t, "deep")
    with open(_p, "w") as _f:
        _f.write("""type T = | Leaf | Node(T, T)
fn deep(n: u32) -> T uses { clock.deadline }
{ let t = Leaf; let i: u32 = 0;
  while i < n invariant i <= n decreases n - i
  { t = if i % 2 == 0 { Node(t, Leaf) } else { Node(Leaf, t) }; i = i + 1 }; t }
fn full(t: T) -> bool uses { } { match t { Leaf => false, Node(l, r) => true } }
fn f(n: u32) -> bool uses { clock.deadline }
{ let a = deep(n); let b = a; a = Node(b, a); full(a) && full(b) }""")

    def _small():
        resource.setrlimit(resource.RLIMIT_STACK, (1 << 19, 1 << 19))
    for _fn, _good in (("f", lambda g: g.stdout == "f(1000000) = True\n"),
                       ("deep", lambda g: g.returncode == 1
                        and "out of stack" in g.stderr)):
        hewc.build(_p, _fn, _b)
        try:
            _g = subprocess.run([_b, "1000000"], text=True, timeout=20,
                                capture_output=True, preexec_fn=_small)
            _ok, _why = _good(_g), f"{_g.returncode} {_g.stderr}"
        except subprocess.TimeoutExpired:
            _ok, _why = False, "timed out"
        case("a deep tree is " + ("copied and freed" if _fn == "f" else
             "refused printing") + " without overflowing the stack", _ok, _why)

    # Recursion that runs out of stack says so, at any size of stack, and
    # polls for the deadline on the way. `wide` has a frame of kilobytes.
    _p, _b = os.path.join(_t, "rec.hew"), os.path.join(_t, "rec")
    with open(_p, "w") as _f:
        _f.write("""type W = { a: u64, b: u64, c: u64, d: u64 }
type X = { a: W, b: W, c: W, d: W }
type Y = { a: X, b: X, c: X, d: X }
fn turn(y: Y, n: u64) -> Y uses { } { let q = y; q.a.a.a = n; q.b = y.a; q }
fn wide(y: Y, n: u32) -> Y decreases n uses { clock.deadline }
{ if n == 0 { y } else { let k = turn(y, n); let j = wide(k, n - 1); j.d = k.a; j } }
fn g(n: u32) -> u64 uses { clock.deadline }
{ let w = W { a: 1, b: 2, c: 3, d: 4 }; let x = X { a: w, b: w, c: w, d: w };
  wide(Y { a: x, b: x, c: x, d: x }, n).d.a.a }
fn slim(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { slim(n - 1) % 7 ^ n % 5 } }""")
    for _fn, _small_n in (("g", "9"), ("slim", "9")):
        hewc.build(_p, _fn, _b)
        for _pre in (None, _small):
            _g = subprocess.run([_b, _small_n], text=True, preexec_fn=_pre,
                                capture_output=True)
            _h = subprocess.run([_b, "4000000000"], text=True, preexec_fn=_pre,
                                capture_output=True)
            case(f"{_fn} recurses, and stops cleanly out of stack"
                 + " on a small one" * bool(_pre),
                 _g.returncode == 0 and _h.returncode == 1
                 and "out of stack" in _h.stderr,
                 f"{_g.stderr} {_h.returncode} {_h.stderr}")

    def _endless_stack():
        resource.setrlimit(resource.RLIMIT_STACK, (
            resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)
    _g = subprocess.run([_b, "4000000000"], text=True, capture_output=True,
                        preexec_fn=_endless_stack,
                        env={**os.environ, "HEW_DEADLINE_MS": "1"})
    case("a compiled recursive call is interrupted", _g.returncode == 1
         and "interrupted" in _g.stderr, _g.stderr)

    _src = ("fn f(v: i32) -> i32 requires v > -2147483648 uses { } { -v }")
    with open(_p, "w") as _f:
        _f.write(_src)
    hewc.build(_p, "f", _b)
    _it = Interp(parse(_src, "<n>"), "<n>")
    _vs = (5, -7, 0, 2147483647, -2147483647)
    _got = [subprocess.run([_b, str(v)], text=True, capture_output=True)
            .stdout.split()[-1] for v in _vs]
    case("compiled as interpreted: what is less than nothing of a variable",
         _got == [str(_it.call("f", [v])) for v in _vs], f"{_got}")
