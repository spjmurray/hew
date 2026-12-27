#!/usr/bin/env python3
"""Law 6, attacked: the prover and the interpreter mean the same thing.

    python3 tests/fuzz.py [N] [SEED] [-v]

Generates small programs that lean on the seams — calls that write through
`&mut` inside conditions, raises that leave writes behind, fallbacks,
shadowing, aliasing, short circuits. Each is run on one input. The prover
is then given that input and asked to accept that something which just
happened did not. A sound prover never can, so any proof is a hole in one
of the two.

Being unable to prove the truth is allowed: a contract may say less than
its body does. Proving a falsehood is not.

`--break` runs it against cores broken on purpose, one law at a time. A
fuzzer that finds nothing has to show it could have.
"""
import ctypes
import multiprocessing
import os
import random
import re
import signal
import sys
from contextlib import contextmanager
from dataclasses import replace
from functools import partial

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewrun                                                      # noqa: E402
import hewvc                                                       # noqa: E402
from hewnum import Bits, Integers                                  # noqa: E402
from hewast import parse                                           # noqa: E402
from hewrun import (Checker, Interp, Record, HewError, Raised,     # noqa: E402
                    snapshot)

LIB = """
type Low = u32 where this <= 60
type In  = { v: Low }
type Out = { a: In, b: In, c: u32, xs: list<In>,
            t: u32, q: In, n: i32 }
    where c <= 60
type At  = { n: i32, k: u32 }
type Byte = u8 where this <= 255
type S   = | Nil | One(u32) | Two(In)

fact twice(n: Low) -> u32 { n * 2 }
fn below(n: u32) -> u32 requires n > 0 ensures result < n uses { } { n / 2 }
fn put(i: &mut In, n: Low) -> bool ensures i.v == n, result uses { }
{ i.v = n; true }
fn flip(i: &mut In) -> bool ensures i.v != old(i.v), result == (i.v == 1)
    uses { } { if i.v == 1 { i.v = Low(2); false } else { i.v = Low(1); true } }
fn risky(i: &mut In, n: u32) -> u32
    ensures i.v == 7, result == n
    uses { } fails { Big when n > 9 && i.v == 9 }
{ if n > 9 { i.v = Low(9); raise Big } else { i.v = Low(7); n } }
fn spin(i: &mut In, n: u32) -> u32 requires n <= 60 ensures i.v <= 60
    uses { clock.deadline }
{ let k = 0; while k < n invariant k <= n decreases n - k
  { i.v = Low(k); k = k + 1 }; k }
fn pick(n: u32) -> S ensures n == 0 ==> result == Nil uses { }
{ if n == 0 { Nil } else { if n < 9 { One(n) } else { Two(In { v: Low(9) }) } } }
fn down(n: u32) -> u32 ensures result == 0 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { down(n - 1) } }
"""


NOT_IN_ORDER = ["f32_from_bits(2143289344)", "0.0f / 0.0f", "sqrt(-1.5f)",
                "f32_from_bits(2139095040) * 0.0f", "fb", "-fa"]
CLAIMS = 3                      # falsehoods offered about each program


class Gen:
    def __init__(self, r):
        self.r = r
        self.masks = r.random() < 0.25
        # Of its own, so that a seed still gives the program it did.
        self.maps = random.Random(repr(r.getstate())).random() < 0.35
        self.floats = random.Random(repr(r.getstate()) + "f").random() < 0.3
        self.twins = random.Random(repr(r.getstate()) + "t").random() < 0.15
        self.asked = {"m": "1", "h": "-1", "c": "(At { k: 1, n: -1 })",
                      "d": "(At { n: 0, k: 1 })"}

    def low(self, n):
        """The low part of a number: as a remainder, or as a mask, which
           is what decides how the prover renders the whole function."""
        return f"& {n - 1}" if self.masks else f"% {n}"

    def signed(self):
        r = self.r
        k, a = r.randint(1, 7), r.randint(-9, 9)
        return r.choice([
            f"n = n / {r.choice([k, -k])}", f"n = (n - {k}) / 2",
            f"n = n % {r.choice([k, -k])}",
            f"n = n - {k}", f"n = {a} - n", f"n = n * {r.randint(-2, 2)}",
            f"n = max(n, {a})", f"n = abs(n) - {k}"])

    def signed_cond(self):
        r = self.r
        k, a = r.randint(2, 5), r.randint(-6, 6)
        op = r.choice(["==", "<", ">", "<=", "!="])
        return r.choice([f"n {op} {a}", f"n / {k} {op} {a}",
                         f"n % {k} {op} {a}", f"-n {op} {a}"])

    def num(self, d=2):
        r = self.r
        if d == 0:
            return r.choice(["x", "y", "t", "o.a.v", "o.b.v", "o.c", "q.v",
                             "o.xs[0].v", str(r.randint(0, 12))])
        e = self.num
        return r.choice([
            lambda: f"(({e(d-1)} + {e(d-1)}) {self.low(32)})",
            lambda: f"({e(d-1)} {self.low(r.choice([2, 4, 8]))})",
            lambda: f"min({e(d-1)}, {e(d-1)})",
            lambda: f"max({e(d-1)}, {e(d-1)})",
            lambda: f"({e(d-1)} / {r.randint(1, 4)})",
            lambda: f"(if {self.cond(d-1)} {{ {e(d-1)} }} else {{ {e(d-1)} }})",
            lambda: self.guarded(e(0)),
            lambda: f"(if {self.signed_cond()} {{ {e(0)} }} else "
                    f"{{ {r.randint(21, 31)} }})",
            lambda: self.guarded(r.choice(["x", "y"])),
            lambda: f"down({r.randint(0, 3)})",
            lambda: e(0), lambda: e(0),
        ])()

    def guarded(self, a):
        """A contract that only makes sense on one side of the `if`."""
        return f"(if {a} > 0 {{ below({a}) }} else {{ {a} }})"

    def interrupted(self, p, v):
        """Written, then stopped before it is written again: the value in
           between is one that only the interrupted exit leaves behind."""
        return (f"t = within 0 {{ {p}.v = Low({v}); let k = down(3); "
                f"{p}.v = Low({v + 9}); k }} else {{ {self.num(1)} }}")

    def untaken(self):
        """A write that fits only on the side that makes it, after which
           something is asked of every element."""
        a, k = self.num(0), self.r.randint(0, 12)
        return (f"if {a} > {k} {{ o.xs[{self.r.randint(0, 1)}].v = "
                f"Low(({a} - {k}) % 16); "
                f"all e in 0 .. len(o.xs) :: o.xs[e].v <= 60 }} "
                "else { true }")

    def grown(self):
        """A list made longer, and then read by position."""
        e = self.num
        return (f"let g = append(append(o.xs, "
                f"In {{ v: Low({e(1)} {self.low(32)}) }}), "
                f"In {{ v: Low({e(1)} {self.low(16)}) }}); "
                f"o.xs[{self.r.randint(0, 1)}].v = "
                f"g[{self.r.randint(0, 3)}].v")

    def shadowed(self, v):
        """The same names, bound again in a block that then ends."""
        return (f"if {self.cond()} {{ let t = 0 + {v}; "
                f"let q = In {{ v: Low({v}) }}; t < 60 }} else {{ true }}")

    def real(self, d=1):
        """An f32. Those that are in no order are common."""
        r, e = self.r, self.real
        if d == 0:
            return r.choice(["fa", "fb", "fa", "fb", "0.0f", "1.5f", "-2.0f",
                             "f32(x)", "f32(n)", "f32(fd)",
                             "f32_from_bits(2143289344)",
                             "f32_from_bits(2139095040)"])
        return r.choice([
            lambda: f"({e(d-1)} {r.choice('+-*/')} {e(d-1)})",
            lambda: f"sqrt({e(d-1)})", lambda: f"(-{e(d-1)})",
            lambda: f"(if {self.real_cond()} {{ {e(d-1)} }} else "
                    f"{{ {e(d-1)} }})", lambda: e(0)])()

    def real_cond(self):
        """Of one thing and itself as often as not: that is where a float is
           not a number."""
        r = self.r
        a, b = r.choice([("fa", "fa"), ("fa", "fb"), ("fb", "fb"),
                         ("fd", "fd"), ("fb", "fa"),
                         (self.real(0), self.real(0))])
        if (a == "fd") != (b == "fd"):
            a = b
        def says(ops):
            return f"{a} {r.choice(ops)} {b}"
        every = ["==", "!=", "<", "<=", ">", ">="]
        return r.choice([lambda: says(every), lambda: says(["==", "<="]),
                         lambda: f"({a} <= {b} || {b} <= {a})",
                         lambda: f"(!({a} < {b}) && !({a} >= {b}))"])()

    def floating(self):
        """A float changed, or asked something."""
        r = self.r
        return r.choice([
            lambda: f"{r.choice(['fa', 'fb'])} = {self.real(2)}",
            lambda: f"fd = f64({self.real()}) {r.choice('+-*/')} "
                    f"{r.choice(['fd', '0.1', '0.0'])}",
            lambda: f"t = if {self.real_cond()} {{ {r.randint(21, 25)} }} else "
                    f"{{ {r.randint(26, 31)} }}",
            lambda: f"t = if {self.real_cond()} {{ {r.randint(21, 25)} }} else "
                    f"{{ {r.randint(26, 31)} }}",
            *[lambda: f"fa = {r.choice(NOT_IN_ORDER)}; "
                      f"t = if {self.real_cond()} {{ {r.randint(21, 25)} }} "
                      f"else {{ {r.randint(26, 31)} }}"] * 4,
            lambda: f"t = u32({self.real()}) % 32",
            lambda: f"n = i32({self.real()}) % 32",
            lambda: f"t = u8({self.real()})", lambda: "t = to_bits(fa) % 32",
            lambda: f"if {self.real_cond()} {{ {self.stmt(0)}; true }} else "
                    f"{{ {self.stmt(0)}; true }}"])()

    def key(self, m):
        r, e = self.r, self.num
        if m in "cd":
            return f"(At {{ k: {self.key('m')}, n: {self.key('h')} }})"
        return r.choice([str(r.randint(0, 5)), f"({e(0)} {self.low(8)})"]) \
            if m == "m" else r.choice(
                [str(r.randint(-3, 3)), "n", f"(n % {r.randint(2, 5)})"])

    def mapped(self):
        """A map changed, or asked something."""
        r, e = self.r, self.num
        m = r.choice("mhhccdd")
        k, j = self.key(m), self.key(m)
        if not re.search(r"\b[a-z][.\w]*\b(?!:)", k):
            self.asked[m] = k
        v = f"In {{ v: Low({e(1)} {self.low(32)}) }}"
        opts = [
            lambda: f"{m} = keep({m}, {k}, {v})",
            lambda: f"{m} = keep(keep({m}, {k}, {v}), {j}, {v})",
            # Changed, and asked at once about what changed.
            lambda: f"{m} = forget({m}, {k}); t = if has({m}, {k}) "
                    f"{{ 40 + len({m}) }} else {{ 50 + len({m}) }}",
            lambda: f"{m} = forget(keep({m}, {k}, {v}), {k}); t = if "
                    f"has({m}, {k}) {{ {m}[{k}].v }} else {{ len({m}) }}",
            lambda: f"{m} = keep({m}, {k}, {v}); t = {m}[{k}].v",
            lambda: f"{m} = keep({m}, {k}, {v}); t = if has({m}, {j}) "
                    f"{{ {m}[{j}].v }} else {{ 50 + len({m}) }}",
            lambda: "let k = At { k: 1, n: n }; c = keep(c, k, q); k.n = 2; "
                    f"t = if has(c, k) {{ c[k].v }} else {{ len(c) }}",
            lambda: f"t = len({m})", lambda: f"t = len(keys({m}))",
            lambda: f"t = if has({m}, {k}) {{ {m}[{k}].v }} else {{ {e(0)} }}",
            lambda: f"if has({m}, {k}) {{ {m}[{k}].v = Low({e(1)} "
                    f"{self.low(16)}); true }} else {{ {m} = "
                    f"keep({m}, {j}, {v}); true }}",
            lambda: f"if has({m}, {k}) {{ put"
                    f"({m}[{k}], Low({e(0)} {self.low(16)})) }} else {{ true }}",
            lambda: f"if {self.cond()} {{ {m} = forget({m}, {k}); true }} else "
                    f"{{ {m} = keep({m}, {k}, {v}); true }}",
            lambda: f"t = if len({m}) > 1 && keys({m})[0]{'.k' * (m in 'cd')} "
                    f"< keys({m})[1]{'.k' * (m in 'cd')} {{ 1 }} else {{ 2 }}",
            lambda: f"t = if all z in keys({m}) :: {m}[z].v < "
                    f"{r.randint(3, 20)} {{ 1 }} else {{ 0 }}"]
        if m == "d":
            opts += [
                lambda: f"d = keep(keep(d, {k}, {v}), {j}, {v}); "
                        f"n = {r.choice(['lowest', 'highest'])}(d).n",
                lambda: f"t = if {k} < {j} {{ 1 }} else {{ if {k} >= {j} "
                        "{ 2 } else { 3 } }",
                lambda: f"if len(d) > 0 && {k} < highest(d) {{ n = "
                        f"key_above(d, {k}).n; true }} else {{ n = 4; true }}",
                lambda: f"if len(d) > 0 && {k} > lowest(d) {{ n = "
                        f"key_below(d, {k}).n; true }} else {{ n = 5; true }}"] * 2
        if m == "h":
            opts += [
                # A key that does not fit, where it is not made.
                lambda: "if x < 10 { let b: ordered<u8, In> = []; "
                        "b = keep(b, Byte(x + 246), q); t = if "
                        f"{r.choice(['lowest', 'highest'])}(b) > 250 "
                        "{ 1 } else { 2 }; true } else { true }",
                lambda: f"h = keep(keep(h, {k}, {v}), {j}, {v}); "
                        f"n = {r.choice(['lowest', 'highest'])}(h)",
                lambda: f"h = keep(keep(h, {k}, {v}), 9, {v}); n = if {j} < 9 "
                        f"{{ key_above(h, {j}) }} else {{ 0 }}",
                lambda: "if len(h) > 0 { n = highest(h) - lowest(h); true } "
                        "else { true }",
                lambda: f"if len(h) > 0 && {k} < highest(h) {{ n = "
                        f"key_above(h, {k}); true }} else {{ n = 4; true }}",
                lambda: f"if len(h) > 0 && {k} > lowest(h) {{ n = "
                        f"key_below(h, {k}); true }} else {{ n = 5; true }}"] * 2
        return r.choice(opts)()

    def place(self):
        return self.r.choice(["o.a", "o.b", "q"])

    def cond(self, d=1):
        r, e = self.r, self.num
        if d == 0:
            return f"{e(0)} {r.choice(['==', '<', '>', '<=', '!='])} {e(0)}"
        return r.choice([
            lambda: self.cond(0),
            lambda: self.signed_cond(),
            lambda: f"put({self.place()}, Low({e(0)} {self.low(32)}))",
            lambda: f"flip({self.place()})",
            lambda: f"({self.cond(d-1)} && {self.cond(d-1)})",
            lambda: f"({self.cond(0)} || flip({self.place()}))",
            lambda: f"({self.cond(0)} && flip({self.place()}))",
            lambda: f"!({self.cond(d-1)})",
        ])()

    def block(self, d, tail=None):
        ss = [self.stmt(d) for _ in range(self.r.randint(1, 2))]
        return "{ " + "; ".join(ss + ([tail] if tail else [])) + " }"

    def stmt(self, d=2):
        r, e = self.r, self.num
        opts = [
            lambda: f"t = {e(2)}",
            lambda: f"{self.place()}.v = Low({e(1)} {self.low(32)})",
            lambda: self.signed(),
            lambda: self.signed(),
            lambda: f"o.c = {e(1)} {self.low(32)}",
            lambda: f"o.xs[{r.randint(0, 1)}].v = Low({e(1)} {self.low(16)})",
            lambda: f"let z = {self.cond(1)}",
            lambda: self.untaken(),
            lambda: self.grown(),
            lambda: f"let q = {self.place()}",
            lambda: f"let t = 0 + {e(1)}",
            lambda: f"o.{r.choice('ab')} = {self.place()}",
            lambda: f"let w = risky({self.place()}, "
                    f"{r.choice([e(1), f'max({e(0)}, 10)'])}) else "
                    f"{{ Big => {{ t = {e(1)}; {e(1)} }} }}",
            lambda: f"t = twice(Low({e(1)} {self.low(16)}))",
        ]
        if self.maps:
            opts += [self.mapped] * 20
        if self.twins:
            opts += [lambda: f"o.xs[1].v = {r.randint(0, 9)}; "
                             "o.xs[0].v = o.xs[1].v"] * 12
        if self.floats:
            opts += [self.floating] * 20
        if d:
            opts += [
                lambda: f"if {self.cond()} {self.block(d-1, 'true')} else "
                        f"{self.block(d-1, 'true')}",
                lambda: f"t = within {r.choice([0, 0, 1000])} {{ "
                        f"{self.stmt(0)}; spin("
                        f"{self.place()}, {r.randint(0, 4)}) }} else "
                        f"{{ {e(1)} }}",
                lambda: self.interrupted(self.place(), r.randint(21, 30)),
                lambda: self.shadowed(r.randint(13, 31)),
                lambda: f"t = match pick({e(1)}) {{ Nil => {e(1)}, One(m) => "
                        f"min(m, {e(1)}), Two(i) => i.v }}",
                lambda: f"let j = 0; while j < {r.randint(0, 3)} invariant "
                        f"j <= 3, len(o.xs) == 2 "
                        f"decreases 3 - j {{ {self.stmt(0)}; j = j + 1 }}",
            ]
        return r.choice(opts)()

    def make(self):
        self.body = "; ".join(self.stmt()
                              for _ in range(self.r.randint(1, 4)
                                             + 3 * self.maps))
        if self.maps:
            self.body += "".join(
                f"; t = t % 32 * 8 + (if has({m}, {k}) {{ 4 + {m}[{k}].v % 4 "
                f"}} else {{ len({m}) % 4 }})" for m, k in self.asked.items())
        self.tail = self.num(1)

    def program(self, args, claim):
        o, x, y, n = args
        at = observe(o)
        given = ", ".join([f"x == {x}", f"y == {y}", f"n == {n}",
                           "len(o.xs) == 2"]
                          + [f"{k} == {v}" for k, v in at.items()])
        return LIB + (
            "fn main(o: &mut Out, x: u32, y: u32, n: i32) -> u32\n"
            f"    requires {given}\n    ensures {claim}\n"
            "    uses { clock.deadline }\n"
            "{ let t = 0 + x; let q = In { v: Low(3) }; "
            + ("let m: map<u32, In> = []; let h: ordered<i32, In> = []; "
               "let c: map<At, In> = []; let d: ordered<At, In> = []; "
               if self.maps else "")
            + ("let fa = f32(x) / f32(y); let fb = f32(n); "
               "let fd = f64(fa) / 3.0; " if self.floats else "")
            + f"{self.body};\n"
            "  o.t = t; o.q = q; o.n = n;"
            f"  {self.tail} }}\n")


def observe(o):
    """Everything the program ends with, its locals included. What cannot
       be seen cannot be caught."""
    f = o.fields
    return {"o.a.v": f["a"].fields["v"], "o.b.v": f["b"].fields["v"],
            "o.c": f["c"], "o.n": f["n"], "o.t": f["t"],
            "o.q.v": f["q"].fields["v"], "o.xs[0].v": f["xs"][0].fields["v"],
            "o.xs[1].v": f["xs"][1].fields["v"]}


def elementwise(xs, r):
    """Falsehoods about every element, or some element, of a list that
       ended up holding `xs`."""
    vs = [x.fields["v"] for x in xs]
    gone = r.choice([v for v in range(61) if v not in vs])
    span = f"i in 0 .. {len(vs)} :: o.xs[i].v"
    twice = [v for v in vs if vs.count(v) > 1]
    if twice:
        return f"one e in o.xs :: e.v == {twice[0]}", "two elements were"
    return r.choice([
        (f"any {span} == {gone}", f"no element was {gone}"),
        (f"all {span} < {max(vs)}", f"an element was {max(vs)}"),
        (f"all {span} > {min(vs)}", f"an element was {min(vs)}")])


def inputs(r):
    def i():
        return Record("In", {"v": r.randint(0, 20)})
    return [Record("Out", {"a": i(), "b": i(), "c": r.randint(0, 20),
                           "n": r.randint(-20, 20), "t": 0, "q": i(),
                           "xs": [i(), i()]}),
            r.choice([0, 1, 2, 9, 10, 20]), r.choice([0, 1, 5, 20]),
            r.randint(-20, 20)]


def attempt(decls, args):
    it = Interp(decls, "<fuzz>")
    try:
        return "ok", it.call("main", args), args[0]
    except Raised as e:
        return "raised", e.variant, args[0]
    except HewError as e:
        return "trap", str(e), args[0]


def fuzz(n, seed, verbose=False, numbers=(Integers, Bits),
         first=False):
    """(holes, falsehoods offered). `numbers` is how the prover may render
       them; each way has to be sound alone. Each program is made from its
       own number, so they are shared among the processors."""
    many = os.cpu_count() or 1
    if n < 2 * many or multiprocessing.current_process().daemon:
        return some(range(n), seed, verbose, numbers, first)
    holes, tried = [], 0
    # What is broken on purpose is broken in a fork as well.
    with multiprocessing.get_context("fork").Pool(many, last) as pool:
        for h, t in pool.imap(partial(
                several, seed=seed, verbose=verbose, numbers=numbers,
                first=first), [range(i, min(i + 4, n))
                               for i in range(0, n, 4)]):
            holes, tried = holes + h, tried + t
            if holes and first:
                break
    return holes, tried


def last():
    """A worker goes when whoever began it does, however that was."""
    ctypes.CDLL(None).prctl(1, signal.SIGKILL)


def several(which, **how):
    return some(which, **how)


def some(which, seed, verbose, numbers, first):
    """`fuzz`, for the programs with these numbers."""
    holes, tried = [], 0
    hewvc.RLIMIT, keep = 300_000, hewvc.RLIMIT
    try:
        for k in which:
            r = random.Random(f"{seed}/{k}")
            g = Gen(r)
            g.make()
            args = inputs(r)
            was = snapshot(args[0])
            given = [was] + args[1:]
            d = parse(g.program(given, "true"), "<fuzz>")
            errs = Checker(d, "<fuzz>").check()
            if errs:
                if verbose:
                    print("static:", errs[0].splitlines()[0][:150])
                continue
            kind, got, o = attempt(d, args)
            if kind != "ok":
                if verbose:
                    print(kind, got.splitlines()[0][:150])
                continue
            seen = {"result": got, **observe(o)}
            # What moved is where a mistake would show.
            before = observe(was)
            moved = [x for x in seen if seen[x] != before.get(x)]
            claims = [(f"{x} != {seen[x]}", f"{x} was {seen[x]}")
                      for x in r.sample(moved, min(CLAIMS, len(moved)))]
            claims.append(elementwise(o.fields["xs"], r))
            for claim, why in claims:
                src = g.program(given, claim)
                c = Checker(parse(src, "<fuzz>"), "<fuzz>")
                c.check()
                tried += 1
                obs = hewvc.verify(c, {"main"}, numbers)
                # It started and it returned, so calling either impossible
                # is a hole too, not a reason to excuse one.
                bad = [q for q in obs if q.result.kind != "PROVED"
                       and q.kind not in ("precondition consistent",
                                          "the exit is reachable")]
                if not bad:
                    holes.append((k, why, src[len(LIB):]))
                    if first:
                        return holes, tried
                elif verbose:
                    print(bad[0].result.kind, bad[0].kind)
    finally:
        hewvc.RLIMIT = keep
    return holes, tried


def breakages():
    """Cores broken on purpose. Each undoes one thing a law asks for."""
    E = hewvc.Engine

    def leaky(orig):
        def merge(self, c, a, b, base):
            v, st = orig(self, c, a, b, base)
            return v, replace(st, path=st.path
                              + a[1].path[len(base.path) + 1:])
        return merge

    def fits_anyway(orig):
        def extreme(self, *a):
            out = orig(self, *a)
            for f in self.ranges_of(out, 0):
                self.define(f)
            return out
        return extreme

    def no_writeback(orig):
        def write(self, place, val, st, line):
            if sys._getframe(1).f_code.co_name == "hand_back" \
                    and not isinstance(place, hewvc.Name):
                return st
            return orig(self, place, val, st, line)
        return write

    def rollback(orig):
        return lambda self, nodes, st: \
            st if len(nodes) == 1 else orig(self, nodes, st)

    def blind_if(orig):
        def x_If(self, n, st, want):
            nm = hewvc.Name
            c, s = self.run(n.cond, st)
            hidden = {"$c": hewvc.Val(c.term, hewvc.T.BOOL)}
            return orig(self, replace(n, cond=nm("$c", n.line)),
                        replace(s, env={**st.env, **hidden}), want)
        return x_If

    def raise_undone(orig):
        def handled(self, n, st, want):
            self.scoped = lambda b, s, d, w=None: E.scoped(
                self, b, replace(s, env={**s.env, **st.env}), d, w)
            try:
                return orig(self, n, st, want)
            finally:
                del self.scoped
        return handled

    def everywhere(orig):
        def element(self, xs, key, st, line):
            el, ix, out = orig(self, xs, key, st, line)
            for f in self.ranged(el, hewvc.State({})).path:
                self.define(f)
            return el, ix, out
        return element

    def first(orig):
        def b_append(self, n, a, st):
            out = orig(self, n, a, st)
            at, _, _ = self.listy(out.ty)
            x = self.coerce(a[1], out.ty.args[0], st, n.line)
            zero = self.coerce(self.literal(0), hewvc.T.U32, st, n.line)
            self.define(at(out.term, zero.term) == x.term)
            return out
        return b_append

    def ordered(orig):
        def x_Bin(self, n, st, want):
            if n.op in hewvc.COMPARE:
                a, s = self.run(n.l, st)
                b, s = self.run(n.r, s)
                if self.floating(a, b):
                    rank = self.z3.Function(f"rank!{a.ty}", a.term.sort(),
                                            self.z3.IntSort(self.ctx))
                    return hewvc.Val(hewvc.COMPARE[n.op](
                        rank(a.term), rank(b.term)), hewvc.T.BOOL), s
            return orig(self, n, st, want)
        return x_Bin

    @contextmanager
    def leaking(env, names):
        env.update(names)
        yield env.__setitem__

    def downwards(orig):
        return lambda self, op, x, y: \
            x / y if op == "/" else orig(self, op, x, y)

    def sign_lost(orig):
        return lambda self, term, w, signed: \
            self.z3.ZeroExt(1, term)

    return [
        ("5: facts leak out of their branch", E, "merge", leaky),
        ("5: an element's type is a global fact", E, "element", everywhere),
        ("4: `append` puts its element first", E, "b_append", first),
        ("4: `forget` forgets nothing", E, "b_forget",
         lambda orig: lambda self, n, a, st: a[0]),
        ("4: one more key is as many keys", E, "one_more",
         lambda orig: lambda self, big, small: big == small),
        ("5: a key fits its type on every path", E, "extreme", fits_anyway),
        ("4: the lowest key is the highest", E, "extreme",
         lambda orig: lambda self, name, rep, m, more, there, first, *a: orig(
             self, name, rep, m, more, there,
             hewvc.operator.ge if first is hewvc.operator.le
             else hewvc.operator.le, *a)),
        ("6: two items that are equal are one", E, "once",
         lambda _: lambda self, *a: ()),
        ("4: every float is in order", E, "x_Bin", ordered),
        ("1: a lent field is not handed back", E, "write", no_writeback),
        ("2: a fallback starts from before", E, "havoc", rollback),
        ("1: a condition's writes are lost", E, "x_If", blind_if),
        ("2: a raise undoes its writes", E, "handled", raise_undone),
        ("11: the interpreter aliases", hewrun, "own",
         lambda _: lambda v, types: v),
        ("6: the interpreter leaks lets", hewrun, "scope",
         lambda _: leaking),
        ("6: integers divide downwards", Integers, "exact", downwards),
        ("6: bits lose the sign", Bits, "load", sign_lost),
    ]


def teeth(n, seed, only=None):
    """Which breakages the fuzzer misses."""
    missed = []
    for label, where, name, wrap in breakages():
        if only and only not in label:
            continue
        orig = getattr(where, name)
        setattr(where, name, wrap(orig))
        try:
            holes, tried = fuzz(
                n, seed, numbers=(Bits,) if where is Bits
                else (Integers, Bits), first=True)
        finally:
            setattr(where, name, orig)
        print(f"  {'caught' if holes else 'MISSED'}  law {label}: "
              f"after {tried} claims", flush=True)
        if not holes:
            missed.append(label)
    return missed


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("-")]
    n = int(a[0]) if a else 200
    seed = a[1] if len(a) > 1 else "hew"
    if "--break" in sys.argv:
        sys.exit(1 if teeth(n, seed, a[2] if len(a) > 2 else None) else 0)
    only = (Bits,) if "--bits" in sys.argv else (Integers, Bits)
    holes, tried = fuzz(n, seed, "-v" in sys.argv, only)
    for k, why, src in holes[:5]:
        print(f"── program {k}: {why}, and the prover disagrees\n{src}\n")
    print(f"{tried} falsehoods offered, {len(holes)} proved")
    sys.exit(1 if holes else 0)
