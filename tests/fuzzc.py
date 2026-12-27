#!/usr/bin/env python3
"""Law 6, for the third implementation: compiled code means what the
interpreter means.

    python3 tests/fuzzc.py [N] [SEED] [-v] [--arena | --tasks]
    python3 tests/fuzzc.py N SEED --break      show it can find something

Generates programs that lean on what C gets wrong — copies, nested lists,
writes through `&mut` between operands, mixed signs and widths. Each runs
in the interpreter, which traps on anything undefined; if it finishes, the
compiled program must print the same line, with the address and
undefined-behaviour sanitisers watching.

The proof is skipped here and nowhere else: a run the interpreter
completes has met every obligation on that input.
"""
import ctypes
import multiprocessing
import os
import random
import signal
import subprocess
import sys
import tempfile
from functools import partial

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                        # noqa: E402
import hewdead                                                       # noqa: E402
from hewast import parse  # noqa: E402
from hewrun import Checker, HewError, Interp, Interrupted          # noqa: E402

LIB = """
type Low = u32 where this <= 60
type In  = { v: Low }
type Row = { cs: list<In>, tag: u32 }
type Sum = | Nil | Num(u32) | Held(In, i32) | Many(list<In>, Row) | Few(u32, bool)
type Vec = { at: list<In>, k: u32 } where len(at) == 3
type Box2 = { vs: list<Vec> } where len(vs) == 2
type Tree = | Leaf | Node(Tree, u32, Tree) | Bag(list<Tree>, u32) | Box(Cage)
type Cage = { t: Tree, s: Sum }
type Out = { a: In, b: In, c: u32, n: i32, s: u8, w: u64, r: Row,
             rows: list<Row>, ns: list<u32>, m: Sum, ms: list<Sum>, t: Tree,
             cage: Cage, ts: list<Tree>, vec: Vec, box: Box2 }

fact twice(n: u32) -> u32 { n * 2 }
fn put(i: &mut In, n: u32) -> u32 requires n <= 60 uses { }
{ let was = i.v; i.v = Low(n); was }
fn bump(o: &mut Out, k: u32) -> u32 uses { }
{ o.c = (o.c + k) % 50; o.a.v = Low(o.c); o.c }
fn relay(i: &mut In, n: u32) -> u32 requires n <= 60 uses { }
{ put(i, n) + put(i, (n + 7) % 60) }
fn two(i: &mut In, n: u32) -> u32 requires n <= 60 uses { }
{ let was = i.v; i.v = Low((was + n) % 60); was + n }
fn grow(r: Row, k: u32) -> Row requires k <= 60 uses { }
{ r.cs = append(r.cs, In { v: Low(k) }); r.tag = r.tag + 1; r }
fn sum(r: Row) -> u32 uses { clock.deadline }
{ let t = 0; let i = 0;
  while i < len(r.cs) invariant true decreases len(r.cs) - i
  { t = t + r.cs[i].v; i = i + 1 }; t }
fn whole(o: Out) -> Out uses { } { o }
fn same(r: Row) -> Row uses { } { r }
fn swap(r: &mut Row, k: u32) -> u32 requires k <= 60 uses { }
{ let was = len(r.cs); r = Row { cs: [In { v: Low(k) }], tag: was }; was }
fn push(cs: &mut list<In>, k: u32) -> u32 requires k <= 60 uses { }
{ cs = append(cs, In { v: Low(k) }); len(cs) }
fn setn(n: &mut u32, k: u32) -> u32 uses { } { let was = n; n = k; was }
fn head(r: &mut Row, k: u32) -> u32 requires k <= 60, len(r.cs) > 0 uses { }
{ r.cs[0].v = Low(k); len(r.cs) }

fn poke(xs: &mut list<In>, k: u32) -> u32 requires k <= 60, len(xs) == 3
    ensures len(xs) == 3 uses { }
{ let was = xs[k % 3].v; xs[k % 3].v = Low(k); was }
fn spin(v: Vec, k: u32) -> Vec requires k <= 60 uses { }
{ v.k = k; v.at[0].v = Low(k); Vec { at: [v.at[2], v.at[0], v.at[1]], k: v.k } }
fn into(v: &mut Vec, w: Vec) -> u32 uses { }
{ let was = v.at; v.at = w.at; v.k = was[0].v; was[2].v }

fn weigh(s: Sum) -> u32 uses { }
{ match s { Num(n) => n, Held(i, k) => i.v, Many(cs, r) => len(cs) + r.tag,
            Few(n, b) => if b { n } else { 0 }, _ => 9 } }
fn trade(s: &mut Sum, k: u32) -> Sum requires k <= 60 uses { }
{ let was = s;
  s = match s { Nil => Num(k), Num(n) => Held(In { v: Low(k) }, -1),
                Held(i, n) => { i.v = Low(k); Many([i, i], Row { cs: [i], tag: k }) },
                Many(cs, r) => { cs = r.cs; Many(cs, r) },
                Few(n, b) => Few(k, !b) };
  was }
fn trim(t: Tree, d: u32) -> Tree decreases d uses { clock.deadline }
{ if d == 0 { Leaf } else { match t {
    Leaf => t, Node(l, v, r) => Node(trim(l, d - 1), v, trim(r, d - 1)),
    Bag(xs, n) => if len(xs) > 0 { Bag([trim(xs[0], d - 1)], n) } else { Leaf },
    Box(c) => { c.t = trim(c.t, d - 1); Box(c) } } } }
fn total(t: Tree, d: u32) -> u32 decreases d uses { clock.deadline }
{ if d == 0 { 1 } else { match t {
    Leaf => 2, Node(l, v, r) => (total(l, d - 1) * 3 + v % 7 + total(r, d - 1)) % 61,
    Bag(xs, n) => if len(xs) > 0 { total(xs[len(xs) - 1], d - 1) } else { n % 61 },
    Box(c) => (weigh(c.s) + total(c.t, d - 1)) % 61 } } }
fn stir(t: &mut Tree, d: u32) -> u32 decreases d uses { clock.deadline }
{ if d == 0 { t = Leaf; 0 } else { let was = t; match t {
    Leaf => { t = Node(Leaf, d, Leaf); d },
    Node(l, v, r) => { let k = stir(l, d - 1); t = Node(r, k + d, l); v % 61 + k },
    Bag(xs, n) => { t = Box(Cage { t: was, s: Num(n) }); 1 },
    Box(c) => { let k = stir(c.t, d - 1); t = Bag([c.t, trim(was, 2)], k); k } } } }
fn turn(t: Tree) -> Tree uses { }
{ t = match t { Node(l, v, r) => { t = l; Node(r, v, t) }, _ => Node(t, 1, Leaf) }; t }
fn even(n: u32) -> bool decreases n uses { clock.deadline }
{ if n == 0 { true } else { let k = odd(n - 1); n > 0 && k } }
fn odd(n: u32) -> bool decreases n uses { clock.deadline }
{ if n == 0 { false } else { even(n - 1) } }
fn tri(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { let m = n % 5; let k = tri(n - 1); (k + n + m) % 61 } }
"""


# With maps in it, a program is as much again to compile.
MAPS = LIB.replace("type Out =", "type At = { n: i32, k: u32, b: u8 }\ntype Out =").replace(
    "ts: list<Tree> }", """ts: list<Tree>, hm: map<u32, Row>, rm: map<At, In>, ro: ordered<At, In>,
             om: ordered<i32, In>, mm: ordered<u8, map<i64, u32>> }""") + """fn learn(m: &mut map<u32, Row>, k: u32, r: Row) -> u32 uses { }
{ let was = len(m); m = keep(m, k, r); was + len(m) }
fn drain(m: ordered<i32, In>, n: u32) -> u32 uses { clock.deadline }
{ let t = 0; let i = 0;
  while i < n && len(m) > 0 invariant true decreases n - i
  { let k = if i % 2 == 0 { lowest(m) } else { highest(m) };
    t = (t * 3 + m[k].v) % 61; m = forget(m, k); i = i + 1 }; t }
fn walk(m: map<u32, Row>) -> u32 uses { clock.deadline }
{ let ks = keys(m); let t = 0; let i = 0;
  while i < len(ks) invariant true decreases len(ks) - i
  { t = (t * 2 + ks[i] + sum(m[ks[i]]) % 61) % 61; i = i + 1 }; t }
"""

MADE = """let hm: map<u32, Row> = [];
    let rm: map<At, In> = [];
    let ro: ordered<At, In> = [];
    let om: ordered<i32, In> = [];
    let mm: ordered<u8, map<i64, u32>> = [];
    """


REALS = """type Pt = { x: f32, y: f64 }
type Pts = { at: list<Pt> } where len(at) == 3
fn nudge(p: &mut Pt, by: f32) -> f32 uses { }
{ let was = p.x; p.x = p.x + by; p.y = p.y - f64(was); was * by }
type Out = { f: Pt, fs: list<Pt>, fv: Pts, """


class Gen:
    def __init__(self, r):
        self.r, self.k, self.depth = r, 0, 0
        self.nums, self.ins, self.rows = ["x", "y"], [], []
        self.sums, self.trees = [], []
        # A program leans on some of it. All of it at once is thin on each.
        self.on = r.choice(["", "maps", "sums", "trees", "maps", "sums trees",
                            "maps sums"])
        self.floats = random.Random(repr(r.getstate())).random() < .35

    def pick(self, *fs):
        return self.r.choice(fs)()

    def lit(self):
        return str(self.r.choice([0, 1, 2, 3, 7, 40, 59]))

    def inplace(self):
        return self.r.choice(["o.a", "o.b", "p.a", "p.b", "o.vec.at[1]",
                              "p.box.vs[1].at[2]"] + self.ins)

    def vec(self):
        return self.r.choice(["o.vec", "p.vec", "o.box.vs[0]", "p.box.vs[1]"])

    def rowplace(self):
        return self.r.choice(["o.r", "p.r", "o.rows[0]", "p.rows[0]"] + self.rows)

    def sumplace(self):
        return self.r.choice(["o.m", "p.m", "o.ms[0]", "p.cage.s"] + self.sums * 3)

    def treeplace(self):
        return self.r.choice(["o.t", "p.t", "o.ts[0]", "o.cage.t"] + self.trees * 3)

    def whole(self, place):
        """One that can be assigned, which an element of a list cannot."""
        while (p := place()).endswith("]"):
            pass
        return p

    def sum_(self):
        return self.pick(
            self.sumplace, self.sumplace, lambda: "Nil",
            lambda: f"Num({self.num(1)})",
            lambda: f"Held({self.inplace()}, {self.signed()})",
            lambda: f"Many({self.rowplace()}.cs, {self.rowplace()})",
            lambda: f"Few({self.num(0)}, {self.cond(0)})",
            lambda: f"trade({self.sumplace()}, {self.num(0)} % 61)",
            lambda: f"(if {self.cond(0)} {{ {self.sumplace()} }} else "
                    f"{{ {self.sumplace()} }})")

    def tree(self):
        def cut():
            return f"trim({self.treeplace()}, {self.r.randint(1, 3)})"

        def twice():
            """One name read, and taken by what runs before it is read."""
            z = self.name()
            return f"(if {self.cond(0)} {{ let {z} = {cut()}; Node({z}, 1, " \
                   f"Node({z}, {self.num(0)}, {z})) }} else {{ Leaf }})"
        return self.pick(
            self.treeplace, self.treeplace, cut, lambda: "Leaf",
            lambda: f"Node({cut()}, {self.num(0)}, {cut()})",
            lambda: f"Node({self.treeplace()}, {self.num(0)}, Leaf)",
            lambda: f"Bag([{cut()}, {self.treeplace()}], {self.num(0)})",
            lambda: f"Box(Cage {{ t: {self.treeplace()}, s: {self.sumplace()} }})",
            lambda: f"turn({self.treeplace()})", twice,
            lambda: f"(if {self.cond(0)} {{ {self.treeplace()} }} else {{ {cut()} }})")

    def match(self, tail):
        """A `match`, each arm ending in `tail()`. The names it binds join
           the ones that may be read, written, lent and moved."""
        arms = []
        if "trees" not in self.on or "sums" in self.on \
                and self.r.random() < .5:
            on = self.sumplace()
            shapes = [("Nil", ()), ("Num", ("nums",)), ("Held", ("ins", None)),
                      ("Many", (None, "rows")), ("Few", ("nums", None))]
        else:
            on = self.pick(self.treeplace, self.treeplace,
                           lambda: f"trim({self.treeplace()}, 3)")
            shapes = [("Leaf", ()), ("Node", ("trees", "nums", "trees")),
                      ("Bag", (None, "nums")), ("Box", (None,))]
        self.r.shuffle(shapes)
        some = self.r.randint(1, len(shapes))
        for vn, kinds in shapes[:some] + [("_", ())] * (some < len(shapes)):
            keep = self.pools()
            names = [self.name() for _ in kinds]
            for nm, kind in zip(names, kinds):
                if kind:
                    setattr(self, kind, getattr(self, kind) + [nm] * 3)
            arms.append(vn + (f"({', '.join(names)})" if names else "")
                        + f" => {tail()}")
            self.restore(keep)
        return f"match {on} {{ {', '.join(arms)} }}"

    def pools(self):
        return [getattr(self, k)[:] for k in self.POOLS]

    def restore(self, keep):
        for k, v in zip(self.POOLS, keep):
            setattr(self, k, v)

    POOLS = ("nums", "ins", "rows", "sums", "trees")

    def num(self, d=2):
        """A u32, always small enough that sums of a few cannot overflow."""
        if d == 0:
            return self.pick(self.lit, lambda: self.r.choice(self.nums),
                             lambda: self.inplace() + ".v")
        a = lambda: self.num(d - 1)                                # noqa: E731
        more = []
        if "sums" in self.on:
            more += [
                lambda: f"(weigh({self.sumplace()}) % 61)",
                lambda: f"(weigh(trade({self.sumplace()}, {a()} % 61)) % 61)"]
        if "maps" in self.on:
            m, h = self.maps()
            k, j = self.key(), self.signed()
            rm, at = self.r.choice(["o.rm", "p.rm", "o.ro", "p.ro"]), self.at
            ro, less = self.r.choice(["o.ro", "p.ro"]), self.less
            more += [
                lambda: f"(if has({m}, {k}) {{ {m}[{k}].tag % 61 }} else "
                        f"{{ {a()} }})",
                lambda: f"(if has({m}, {k}) {{ sum({m}[{k}]) % 61 }} else "
                        f"{{ len({m}) }})",
                lambda: f"(if has({h}, {j}) {{ put({h}[{j}], {a()}) }} else "
                        f"{{ {a()} }})",
                lambda: f"(if has({h}, {j}) && {j} < highest({h}) {{ "
                        f"{h}[key_above({h}, {j})].v }} else {{ 60 }})",
                lambda: f"(if len({h}) > 0 && lowest({h}) < {j} {{ "
                        f"{h}[key_below({h}, {j})].v }} else {{ 60 }})",
                lambda: f"drain({h}, {self.r.randint(0, 4)})",
                lambda: f"walk({m})", lambda: f"(len({m}) + len({h}))",
                lambda: f"(learn({m}, {k}, {self.rowplace()}) % 61)",
                lambda: f"len(forget({m}, {k}))",
                lambda: f"(if has({rm}, {at()}) {{ {rm}[{at()}].v }} else "
                        f"{{ len({rm}) }})",
                lambda: f"(if {at()} {less()} {at()} {{ {a()} }} else "
                        f"{{ {a()} }})",
                lambda: f"(if len({ro}) > 0 && lowest({ro}) {less()} {at()} "
                        f"{{ highest({ro}).k % 61 }} else {{ {a()} }})",
                lambda: f"(if len({ro}) > 0 && {at()} < highest({ro}) && "
                        f"lowest({ro}) < highest({ro}) {{ {ro}[key_above({ro}, "
                        f"lowest({ro}))].v + key_below({ro}, highest({ro})).k "
                        f"% 61 }} else {{ {a()} }})",
                lambda: f"(if {at()} == {at()} {{ {a()} }} else {{ {a()} }})",
                lambda: f"(if len({rm}) > 0 && keys({rm})[0] != {at()} "
                        f"{{ keys({rm})[0].k % 61 }} else {{ {a()} }})",
                lambda: f"(scatter({self.r.choice([0, 7])}, {at()}, {a()}) "
                        "% 61)"]
        if "trees" in self.on:
            more += [
                lambda: f"total({self.treeplace()}, {self.r.randint(0, 5)})",
                lambda: f"(stir({self.treeplace()}, "
                        f"{self.r.randint(0, 4)}) % 61)",
                lambda: f"tri({a()} % 9)",
                lambda: f"(if {self.r.choice(['even', 'odd'])}({a()} % 8) "
                        f"{{ {a()} }} else {{ {a()} }})"]
        if self.on:
            more.append(lambda: f"({self.match(lambda: self.num(0))})")
        if self.floats:
            more += [self.real_num] * 6
        return self.pick(
            *more,
            self.lit, lambda: self.r.choice(self.nums),
            lambda: self.inplace() + ".v", lambda: "o.c", lambda: "p.c",
            lambda: f"(({a()} + {a()}) % 61)",
            lambda: f"({a()} * {self.lit()} % 61)",
            lambda: f"({a()} / {self.r.randint(1, 9)})",
            lambda: f"(twice({a()}) % 61)",
            lambda: f"min({a()}, {a()})", lambda: f"max({a()}, {a()})",
            lambda: f"(shl({a()}, {self.r.choice([0, 1, 31, 32])}) % 61)",
            lambda: f"shr({a()}, {self.lit()})", lambda: f"popcount({a()})",
            lambda: f"(scatter({self.r.choice([0, 1, 11400714819323198485])}, "
                    f"{a()}, {a()}) % 61)",
            lambda: f"(({a()} ^ {a()}) % 61)",
            lambda: f"({self.inplace()}.v + put({self.inplace()}, {a()}))",
            lambda: f"(relay({self.inplace()}, {a()}) % 61)",
            lambda: f"(two({self.inplace()}, put({self.inplace()}, {a()})) % 61)",
            lambda: f"(bump({self.r.choice('op')}, {a()}) % 61)",
            lambda: f"(sum({self.rowplace()}) % 61)",
            lambda: f"(sum(grow({self.rowplace()}, {a()})) % 61)",
            lambda: f"head({self.rowplace()}, {a()})",
            lambda: f"swap({self.rowplace()}, {a()})",
            lambda: f"push({self.rowplace()}.cs, {a()})",
            lambda: f"(setn({self.r.choice(['o.c', 'p.c', 'o.r.tag'])}, "
                    f"{a()}) % 61)",
            lambda: f"o.ns[{a()} % len(o.ns)]",
            lambda: f"len({self.rowplace()}.cs)",
            lambda: f"(if {self.cond(d - 1)} {{ {a()} }} else {{ {a()} }})")

    def real(self, w=32, d=2):
        """A float of this width, NaN and the infinities as likely as not."""
        r, s = self.r, "f" * (w == 32)
        at = "xy"[w == 64]
        if d == 0:
            return r.choice([
                f"o.f.{at}", f"p.f.{at}", f"o.fs[1].{at}", f"p.fs[0].{at}",
                f"o.fv.at[2].{at}", "0.0" + s, "0.1" + s, "-3.25" + s,
                "1.0e-38" + s, "7.0e37" + s, "16777217.0" + s,
                f"f{w}({self.num(0)})", f"f{w}({self.r.choice(['o.n', 'o.w'])})",
                f"f{w}(o.f.{'yx'[w == 64]})", f"f{w}_from_bits(o.c)",
                f"f{w}_from_bits({[2143289344, 9218868437227405312][w == 64]})"])
        a = lambda: self.real(w, d - 1)                            # noqa: E731
        return self.pick(
            *[lambda: f"({a()} {r.choice('+-*/')} {a()})"] * 4,
            lambda: f"sqrt({a()})", lambda: f"(-{a()})",
            lambda: f"(if {self.real_cond()} {{ {a()} }} else {{ {a()} }})",
            lambda: f"nudge({r.choice('op')}.f, {self.real(32, d - 1)})"
            if w == 32 else f"f64({self.real(32, d - 1)})", a)

    def real_cond(self):
        w = self.r.choice([32, 64])
        return f"{self.real(w, 1)} " \
               f"{self.r.choice(['<', '>', '<=', '>=', '==', '!='])} " \
               f"{self.real(w, 1)}"

    def real_num(self):
        """A u32 no more than 60 that a float decides."""
        r, w = self.r, self.r.choice([32, 64])
        return self.pick(
            lambda: f"(u32({self.real(w)}) % 61)",
            lambda: f"min(u8({self.real(w)}), 60)",
            lambda: f"(if {self.real_cond()} {{ {self.num(0)} }} else "
                    f"{{ {self.num(0)} }})",
            lambda: f"(if i32({self.real(w)}) < {self.signed()} {{ 4 }} else "
                    f"{{ if i64({self.real(w)}) > 9 {{ 5 }} else {{ 6 }} }})",
            lambda: f"(to_bits({self.real()}) % 61)")

    def real_stmt(self):
        r = self.r
        who = r.choice(["o.f", "p.f", "o.fs[1]", "p.fs[0]", "o.fv.at[2]"])
        i = self.name()
        return self.pick(
            lambda: f"{who}.x = {self.real()};",
            lambda: f"{who}.y = {self.real(64)};",
            lambda: f"o.fs = append(o.fs, Pt {{ x: {self.real()}, "
                    f"y: {self.real(64)} }});",
            lambda: f"p.fv = o.fv;",
            lambda: f"let {i} = 0; while {i} < 9 && {self.real_cond()} "
                    f"invariant true decreases 9 - {i} {{ {who}.x = "
                    f"{who}.x * 1.5f + {self.real(32, 1)}; {i} = {i} + 1 }};")

    def maps(self):
        return self.r.choice(["o.hm", "p.hm"]), self.r.choice(["o.om", "p.om"])

    def key(self):
        return self.r.choice(["1", "2", "3", "x", "o.c", "4294967295"])

    def less(self):
        return self.r.choice(["<", ">", "<=", ">="])

    def at(self):
        """A key that is a record, its fields in either order."""
        r = self.r
        k, n = f"k: {self.key()}", f"n: {r.choice(['-1', '0', 'o.n'])}"
        return "(At { " + ", ".join(r.choice([[k, n, "b: 1"], [n, "b: 2", k]])) \
            + " })"

    def signed(self):
        return self.r.choice([
            "o.n", "p.n", "-3", "4", f"(o.n / {self.r.choice(['-2', '3'])})",
            "(o.n % -3)", "(p.n + 1)", "(o.n * -1)"])

    def cond(self, d=1):
        return self.pick(
            lambda: f"{self.num(d)} {self.r.choice(['<', '>=', '==', '!='])} "
                    f"{self.num(d)}",
            lambda: f"{self.signed()} {self.r.choice(['<', '>'])} "
                    f"{self.r.choice([self.num(0), self.signed(), 'o.w'])}",
            lambda: f"({self.num(0)} < 9 && put({self.inplace()}, "
                    f"{self.num(0)}) < 9)",
            lambda: f"({self.num(0)} < 9 || put({self.inplace()}, "
                    f"{self.num(0)}) < 9)",
            lambda: f"!({self.num(0)} == {self.num(0)})")

    def name(self):
        self.k += 1
        return f"l{self.k}"

    def small(self):
        return f"Low({self.num()} % 61)"

    def row(self):
        return self.pick(
            self.rowplace, lambda: f"grow({self.rowplace()}, {self.num(1)} % 61)",
            lambda: f"same({self.rowplace()})",
            lambda: f"whole({self.r.choice('op')}).r",
            lambda: f"Row {{ cs: [In {{ v: {self.small()} }}], tag: 1 }}",
            lambda: f"Row {{ cs: append({self.rowplace()}.cs, {self.inplace()}),"
                    f" tag: 2 }}",
            lambda: f"(if {self.cond()} {{ {self.rowplace()} }} else "
                    f"{{ grow({self.rowplace()}, 5) }})")

    def stmt(self):
        def let(pool, value):
            v = value()
            # Now and then an old name, for a second binding to hide.
            n = self.r.choice(pool) if pool and self.r.random() < .1 \
                else self.name()
            pool.append(n)
            return f"let {n} = {v};"

        def loop():
            i, s = self.name(), self.name()
            turn = f"let {s} = o.m; trade(o.m, {self.lit()}); " \
                   f"o.c = weigh({s}) % 50; " if "sums" in self.on else ""
            return (f"let {i} = 0; while {i} < {self.r.randint(1, 4)} "
                    f"invariant true decreases 9 - {i} "
                    f"{{ {turn}{self.body(3)} {i} = {i} + 1 }};")

        def rename():
            # One record under a second name. The second is changed, now and
            # then the first is, and either is read.
            a, b = self.name(), self.name()
            it = lambda: self.r.choice((a, b))
            to = b if self.r.random() < .8 else a
            steps = [
                lambda: f"{to}.tag = {self.num()};",
                lambda: f"{to}.cs = o.r.cs;",
                lambda: f"if {self.cond()} {{ {to}.tag = 3; }};",
                lambda: f"o.w = o.w + ({it()}.tag + sum({it()}));",
                lambda: f"o.rows = append(o.rows, {it()});",
                lambda: f"o.r = {it()};"]
            return f"let {a} = {self.row()}; let {b} = {a}; " + " ".join(
                f() for f in [self.r.choice(steps), self.r.choice(steps),
                              steps[0], self.r.choice(steps), steps[3]])
        opts = [
            rename, rename, lambda: let(self.nums, self.num), lambda: let(self.ins, self.inplace),
            lambda: let(self.rows, self.row),
            lambda: f"{self.inplace()}.v = {self.small()};",
            lambda: f"{self.r.choice('op')}.c = {self.num()};",
            lambda: f"{self.r.choice('op')}.n = {self.signed()};",
            lambda: f"o.w = o.w + {self.num()};", lambda: "o.s = 200;",
            lambda: f"{self.rowplace()}.cs[0].v = {self.small()};",
            lambda: f"o.r = {self.row()};", lambda: f"p.r = {self.row()};",
            lambda: f"o.rows = append(o.rows, {self.row()});",
            lambda: "o.rows = append(o.rows, o.rows[0]);",
            lambda: f"o.ns = append(o.ns, {self.num(0)});",
            lambda: "p = o;", lambda: "o = p;",
            lambda: f"{self.r.choice('op')}.vec = spin({self.vec()}, "
                    f"{self.small()});",
            lambda: f"poke({self.vec()}.at, {self.small()});",
            lambda: f"{self.vec()}.at = {self.vec()}.at;",
            lambda: "o.c = into(o.vec, p.box.vs[0]) % 50;",
            lambda: f"{{ let {self.r.choice(self.nums)} = {self.num()}; "
                    f"o.c = {self.num()}; }};",
            lambda: f"{self.num()};"]
        if "maps" in self.on:
            m, h = self.maps()
            m2, h2 = self.maps()
            k, j = self.key(), self.signed()
            b, i = self.r.choice(["7", "8", "255"]), self.name()
            step = self.r.choice(["1", "33", "4096"])
            rm = self.r.choice(["o.rm", "p.rm", "o.ro", "p.ro"])
            q, other = self.at(), "o" + rm[1:]
            opts += [
                lambda: f"{rm} = keep({rm}, {q}, In {{ v: {self.small()} }});",
                lambda: f"{{ let k = {q}; {rm} = keep({rm}, k, {self.inplace()});"
                        f" k.k = {self.num(0)}; {rm} = forget({rm}, k); }};",
                lambda: f"if has({rm}, {q}) {{ {rm}[{q}].v = {self.small()}; "
                        f"true }} else {{ {rm} = forget({other}, {q}); true }};",
                lambda: f"let {i} = 0; while {i} < {self.r.randint(9, 40)} "
                        f"invariant true decreases 99 - {i} {{ {rm} = keep("
                        f"{rm}, At {{ k: {i} * {step}, b: 1, n: o.n }}, o.a); "
                        f"{i} = {i} + 1 }};",
                lambda: f"{m} = keep({m}, {k}, {self.row()});",
                lambda: f"{m} = keep({m2}, {k}, {self.rowplace()});",
                lambda: f"{h} = keep({h}, {j}, In {{ v: {self.small()} }});",
                lambda: f"{h} = forget({h2}, {j});",
                lambda: f"{m} = forget({m}, {k});", lambda: f"{m} = {m2};",
                lambda: f"if has({m}, {k}) {{ {m}[{k}].cs = append("
                        f"{m}[{k}].cs, {self.inplace()}); true }} else "
                        "{ true };",
                lambda: f"if has({m}, {k}) {{ {m} = keep({m}, 2, {m}[{k}]); "
                        "true } else { true };",
                # Enough of them to outgrow what a map starts with, some of
                # them alike to the hash it starts with.
                lambda: f"let {i} = 0; while {i} < {self.r.randint(9, 40)} "
                        f"invariant true decreases 99 - {i} {{ {m} = keep({m},"
                        f" {i} * {step}, o.r); {i} = {i} + 1 }};",
                lambda: f"if has(o.mm, {b}) {{ o.mm = keep(o.mm, {b}, "
                        f"keep(o.mm[{b}], {j}, {self.num(0)})); true }} else "
                        f"{{ let {i}: map<i64, u32> = []; "
                        f"o.mm = keep(o.mm, {b}, {i}); true }};"] * 2
        if "sums" in self.on:
            opts += [
                lambda: let(self.sums, self.sum_),
                lambda: let(self.sums, self.sum_),
                lambda: f"{self.whole(self.sumplace)} = {self.sum_()};",
                lambda: f"o.ms = append(o.ms, {self.sumplace()});"]
        if "trees" in self.on:
            opts += [
                lambda: let(self.trees, self.tree),
                lambda: let(self.trees, self.tree),
                lambda: f"{self.whole(self.treeplace)} = {self.tree()};",
                lambda: f"o.ts = append(o.ts, {self.tree()});"]
        if self.floats:
            opts += [self.real_stmt] * 10
        if self.depth < 2 and self.on:
            opts += [lambda: self.match(lambda: f"{{ {self.body(2)} o.c = "
                                                f"{self.num(1)} }}") + ";"] * 2
        if self.depth < 2:
            opts += [loop, lambda: f"if {self.cond()} {{ {self.body(2)} o.c = "
                                   f"{self.num()} }} else {{ {self.body(2)} "
                                   f"o.c = {self.num()} }};"]
        return self.pick(*opts)

    def body(self, n):
        keep = self.pools()
        self.depth += 1
        out = " ".join(self.stmt() for _ in range(self.r.randint(1, n)))
        self.depth -= 1
        self.restore(keep)
        return out

    def recursive(self):
        """A function that calls itself between statements that read and
           write what it was lent and what it owns."""
        keep, self.depth = self.pools(), 1
        before = " ".join(self.stmt() for _ in range(self.r.randint(1, 3)))
        call = f"let k = again(o, {self.r.choice(['p', 'p', 'q'])}, " \
               f"{self.num(0)}, y, d - 1);"
        after = " ".join(self.stmt() for _ in range(self.r.randint(1, 2)))
        out = f"""
fn again(o: &mut Out, p: Out, x: u32, y: u32, d: u32) -> u32
    decreases d uses {{ clock.deadline }}
{{ if d == 0 {{ o.c + x }} else {{ let q = p; {before}
    {call} {after} (k + {self.num(1)}) % 61 }} }}
"""
        self.restore(keep)
        self.depth = 0
        return out

    def program(self):
        more = self.recursive() if self.on else ""
        body = "\n    ".join(self.stmt() for _ in range(self.r.randint(3, 10)))
        if more:
            body = f"again(o, p, x, y, {self.r.randint(1, 3)});\n    {body}"
        vec = "Vec { at: [In { v: Low(1) }, In { v: Low(x) }, In { v: Low(9) }]," \
              " k: 4 }"
        row = "Row { cs: [In { v: Low(3) }, In { v: Low(8) }], tag: 0 }"
        maps = "maps" in self.on
        made, held = (MADE, ", hm: hm, rm: rm, ro: ro, om: om, mm: mm") if maps else ("", "")
        # Of some, all that is asked for is a number. The rest is worked out
        # for nobody, and what is never read is left out of the program.
        ends, gives = self.r.choice('op'), "Out"
        if self.r.random() < .35:
            ends, gives = self.num(), "u32"
        lib = MAPS if maps else LIB
        if self.floats:
            lib = lib.replace("type Out = { ", REALS)
            held += ", f: here, fs: [here, Pt { x: -0.0f, y: 1.0 / 3.0 }], " \
                    "fv: Pts { at: [here, here, here] }"
            made += "let here = Pt { x: f32(x) / 7.0f, y: 0.1 };\n    "
        return lib + more + f"""
fn go(x: u32, y: u32) -> {gives}
    requires x <= 60, y <= 60
    uses {{ clock.deadline }}
{{
    {made}let o = Out {{ a: In {{ v: Low(x) }}, b: In {{ v: Low(1) }}, c: y, n: -7,
                  s: 3, w: 5000000000, r: {row},
                  rows: [{row}], ns: [x, 2], m: Num(x),
                  ms: [Held(In {{ v: Low(2) }}, -4)], t: Node(Leaf, y, Leaf),
                  cage: Cage {{ t: Leaf, s: Nil }}, ts: [Leaf], vec: {vec}, box: Box2 {{ vs: [{vec}, {vec}] }}{held} }};
    let p = o;
    {body}
    {ends}
}}
"""


SAN = [*(["-DHEW_ARENA"] if "--arena" in sys.argv else []),
       *(["-DHEW_TASKS"] if "--tasks" in sys.argv else []), "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]


def one(src, args, tmp):
    """"skip", "refused", "agree", or the disagreement."""
    decls = parse(src, "fuzz.hew")
    c = Checker(decls, "fuzz.hew")
    errs = c.check()
    if errs:
        return "skip", errs[0]
    try:
        want = f"go({args[0]}, {args[1]}) = " \
               f"{Interp(decls, 'fuzz.hew').call('go', list(args))}"
    except (HewError, Interrupted) as e:
        return "skip", str(e)
    try:
        csrc = hewc.emit(decls, c, "fuzz.hew", "go")
    except hewc.Refused as e:
        return "refused", str(e)
    exe = os.path.join(tmp, "a.out")
    b = subprocess.run(["cc", *SAN, "-std=gnu11", "-w", "-x", "c", "-", "-o",
                        exe, "-lm"], input=csrc, text=True, capture_output=True)
    if b.returncode:
        return "DISAGREE", "does not compile: " + b.stderr[:800]
    try:
        g = subprocess.run([exe, *map(str, args)], text=True,
                           capture_output=True, timeout=20)
    except subprocess.TimeoutExpired:
        return "DISAGREE", f"want {want}\ngot  no end to it"
    got = g.stdout.strip()
    if g.returncode or got != want:
        return "DISAGREE", f"want {want}\ngot  {got}\n{g.stderr[:1500]}"
    return "agree", ""


def legal(r, tries=40):
    """A program that passes the static checks. Most of what fails lends one
       place twice in a call, which nothing here tries to avoid."""
    for _ in range(tries):
        src = Gen(r).program()
        if not Checker(parse(src, "fuzz.hew"), "fuzz.hew").check():
            break
    return src


def numbered(i, seed):
    """Program `i` of a seed, and what came of it."""
    r = random.Random(f"{seed}/{i}")
    src = legal(r)
    with tempfile.TemporaryDirectory() as tmp:
        return i, src, *one(src, (r.randint(0, 60), r.randint(0, 60)), tmp)


def last():
    """A worker goes when whoever began it does, however that was."""
    ctypes.CDLL(None).prctl(1, signal.SIGKILL)


def fuzz(n, seed, verbose=False, first=False):
    """Each program is made from its own number, so they are shared among
       the processors. What is broken on purpose is broken in a fork too."""
    tally, bad, why = {}, [], {}
    with multiprocessing.get_context("fork").Pool(
            initializer=last) as pool:
        for i, src, verdict, detail in pool.imap(
                partial(numbered, seed=seed), range(n)):
            tally[verdict] = tally.get(verdict, 0) + 1
            if verdict == "DISAGREE":
                bad.append((i, src, detail))
                if first:
                    break
            elif detail:
                k = verdict + ": " + detail.split(": ", 1)[-1][:90]
                why[k] = why.get(k, 0) + 1
    if verbose:
        for k, v in sorted(why.items(), key=lambda x: -x[1])[:12]:
            print(f"  {v:4} {k}")
    return tally, bad


def field_alone(live, name, field=None):
    """A field is dead once nobody reads it by itself again."""
    return (name, field) in live if field is not None \
        else hewc_wanted(live, name)


def name_alone(live, name, field=None):
    """A name is dead though one of its fields is still to be read."""
    return hewc_wanted(live, name, field) if field is not None \
        else name in live


hewc_wanted = hewc.Deaths.wanted


def breakages():
    """Backends broken on purpose, one property at a time."""
    E = hewc.Emitter

    def shallow(self, dst, v, ty):
        self.out.append(f"{dst} = {v.c};")

    def unpinned(self, n):
        return False

    def unsigned(t):
        return False

    make_sum, make_node = E.sum_type, E.node_type

    def stale_sum(self, t):
        name = make_sum(self, t)
        self.struct_c = [c.replace("if (a->tag != b->tag)", "if (0)")
                         for c in self.struct_c]
        return name

    def shared_node(self, t, name):
        make_node(self, t, name)
        self.struct_c = [c.replace(f"hew_later({name}_copy_node, a, *b)",
                                   "*a = *b") for c in self.struct_c]

    def all_last(self, n, live):
        self.last.update(id(x) for x in hewc.walk(n))
        return live

    def unheeded(self, ns, live):
        for n in reversed(ns):
            live = self.go(n, live)
        return live

    def grabbed(self, fn, given=frozenset()):
        return whole(self, fn, self.takes(fn))
    whole = E.function

    def unchanged(self, n):
        return frozenset()

    def shared(self, c, t):
        return ("" if self.owning(t) else "    static") + keep(self, c, t)
    keep = E.storage

    place = hewdead.Wanted.innermost
    return [("a write is looked for in another function", hewdead.Wanted,
             "innermost", lambda self, t, fn: place(self, t, self.fn)),
            ("copies are shallow", E, "own", shallow),
            ("operands are not pinned", E, "impure", unpinned),
            ("mixed signs are not widened", hewc, "signed_op", unsigned),
            ("a sum keeps its old payload when its variant changes", E,
             "sum_type", stale_sum),
            ("a match binder is never a copy", E, "told",
             lambda self, nm, src, body: False),
            ("a tree is copied by its root", E, "node_type",
             shared_node),
            ("every use of a name is its last", hewc.Deaths, "go", all_last),
            ("a field dies while its record is wanted", hewc.Deaths, "wanted",
             staticmethod(field_alone)),
            ("a record dies while its field is wanted", hewc.Deaths, "wanted",
             staticmethod(name_alone)),
            ("an operand is dead before the next has run", hewc.Deaths,
             "seq", unheeded),
            ("a recursive call shares its caller's variables", E, "storage",
             shared),
            ("an argument is taken while its caller wants it", E, "function",
             grabbed),
            ("a renamed record is read as it was before a write", hewc.Renamed,
             "changed", unchanged)]


def main(argv):
    pos = [a for a in argv if not a.startswith("-")]
    n = int(pos[0]) if pos else 100
    seed = pos[1] if len(pos) > 1 else "0"
    if "--break" in argv:
        blind = 0
        for label, obj, attr, fn in breakages():
            keep = vars(obj)[attr]
            setattr(obj, attr, fn)
            try:
                _, bad = fuzz(n, seed, first=True)
            finally:
                setattr(obj, attr, keep)
            print(f"  found  {label} (program {bad[0][0]})" if bad else
                  f"  MISSED  {label}", flush=True)
            blind += not bad
        return 1 if blind else 0
    tally, bad = fuzz(n, seed, "-v" in argv)
    print(f"{n} programs: " + "  ".join(f"{k}: {v}" for k, v in
                                        sorted(tally.items())))
    for i, src, detail in bad[:2]:
        print(f"\nprogram {i}, seed {seed}\n{src[len(LIB):]}\n{detail}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
