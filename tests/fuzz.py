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
import os
import random
import sys
from contextlib import contextmanager
from dataclasses import replace

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewrun                                                      # noqa: E402
import hewvc                                                       # noqa: E402
from hewast import parse                                           # noqa: E402
from hewrun import (Checker, Interp, Record, HewError, Raised,     # noqa: E402
                    snapshot)

LIB = """
type Low = u32 where this <= 60
type In  = { v: Low }
type Out = { a: In, b: In, c: u32, xs: list<In> } where c <= 60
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


class Gen:
    def __init__(self, r):
        self.r = r

    def num(self, d=2):
        r = self.r
        if d == 0:
            return r.choice(["x", "y", "t", "o.a.v", "o.b.v", "o.c", "q.v",
                             "o.xs[0].v", str(r.randint(0, 12))])
        e = self.num
        return r.choice([
            lambda: f"(({e(d-1)} + {e(d-1)}) & 31)",
            lambda: f"({e(d-1)} & {r.choice([1, 3, 7])})",
            lambda: f"min({e(d-1)}, {e(d-1)})",
            lambda: f"max({e(d-1)}, {e(d-1)})",
            lambda: f"({e(d-1)} / {r.randint(1, 4)})",
            lambda: f"(if {self.cond(d-1)} {{ {e(d-1)} }} else {{ {e(d-1)} }})",
            lambda: self.guarded(e(0)),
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

    def shadowed(self, v):
        """The same names, bound again in a block that then ends."""
        return (f"if {self.cond()} {{ let t = 0 + {v}; "
                f"let q = In {{ v: Low({v}) }}; t < 60 }} else {{ true }}")

    def place(self):
        return self.r.choice(["o.a", "o.b", "q"])

    def cond(self, d=1):
        r, e = self.r, self.num
        if d == 0:
            return f"{e(0)} {r.choice(['==', '<', '>', '<=', '!='])} {e(0)}"
        return r.choice([
            lambda: self.cond(0),
            lambda: f"put({self.place()}, Low({e(0)} & 31))",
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
            lambda: f"{self.place()}.v = Low({e(1)} & 31)",
            lambda: f"o.c = {e(1)} & 31",
            lambda: f"o.xs[{r.randint(0, 1)}].v = Low({e(1)} & 15)",
            lambda: f"let z = {self.cond(1)}",
            lambda: f"let q = {self.place()}",
            lambda: f"let t = 0 + {e(1)}",
            lambda: f"o.{r.choice('ab')} = {self.place()}",
            lambda: f"let w = risky({self.place()}, "
                    f"{r.choice([e(1), f'max({e(0)}, 10)'])}) else "
                    f"{{ Big => {{ t = {e(1)}; {e(1)} }} }}",
            lambda: f"t = twice(Low({e(1)} & 15))",
        ]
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
                              for _ in range(self.r.randint(1, 4)))
        self.tail = self.r.choice(["t", "q.v", self.num(1)])

    def program(self, args, claim):
        o, x, y = args
        at = observe(o)
        given = ", ".join([f"x == {x}", f"y == {y}", "len(o.xs) == 2"]
                          + [f"{k} == {v}" for k, v in at.items()])
        return LIB + (
            "fn main(o: &mut Out, x: u32, y: u32) -> u32\n"
            f"    requires {given}\n    ensures {claim}\n"
            "    uses { clock.deadline }\n"
            f"{{ let t = 0 + x; let q = In {{ v: Low(3) }}; {self.body};\n"
            f"  {self.tail} }}\n")


def observe(o):
    f = o.fields
    return {"o.a.v": f["a"].fields["v"], "o.b.v": f["b"].fields["v"],
            "o.c": f["c"], "o.xs[0].v": f["xs"][0].fields["v"],
            "o.xs[1].v": f["xs"][1].fields["v"]}


def inputs(r):
    def i():
        return Record("In", {"v": r.randint(0, 20)})
    return [Record("Out", {"a": i(), "b": i(), "c": r.randint(0, 20),
                           "xs": [i(), i()]}),
            r.choice([0, 1, 2, 9, 10, 20]), r.choice([0, 1, 5, 20])]


def attempt(decls, args):
    it = Interp(decls, "<fuzz>")
    try:
        return "ok", it.call("main", args), args[0]
    except Raised as e:
        return "raised", e.variant, args[0]
    except HewError as e:
        return "trap", str(e), args[0]


def fuzz(n, seed, verbose=False):
    """(holes, falsehoods offered)"""
    holes, tried = [], 0
    hewvc.RLIMIT, keep = 300_000, hewvc.RLIMIT
    try:
        for k in range(n):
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
            what = r.choice(moved)
            src = g.program(given, f"{what} != {seen[what]}")
            c = Checker(parse(src, "<fuzz>"), "<fuzz>")
            c.check()
            tried += 1
            obs = hewvc.verify(c, {"main"})
            # The program did return, so a contradiction at its exit is a
            # hole too, not a reason to excuse one.
            bad = [q for q in obs if q.result.kind != "PROVED"
                   and q.kind != "the exit is reachable"]
            if not bad:
                holes.append((k, f"{what} was {seen[what]}", src[len(LIB):]))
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

    def no_writeback(orig):
        def write(self, place, val, st, line):
            if sys._getframe(1).f_code.co_name == "leave" \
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

    @contextmanager
    def leaking(env, names):
        env.update(names)
        yield env.__setitem__

    return [
        ("5: facts leak out of their branch", E, "merge", leaky),
        ("1: a lent field is not handed back", E, "write", no_writeback),
        ("2: a fallback starts from before", E, "havoc", rollback),
        ("1: a condition's writes are lost", E, "x_If", blind_if),
        ("2: a raise undoes its writes", E, "handled", raise_undone),
        ("11: the interpreter aliases", hewrun, "own",
         lambda _: lambda v, types: v),
        ("6: the interpreter leaks lets", hewrun, "scope",
         lambda _: leaking),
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
            holes, tried = fuzz(n, seed)
        finally:
            setattr(where, name, orig)
        print(f"  {'caught' if holes else 'MISSED'}  law {label}: "
              f"{len(holes)} of {tried}")
        if not holes:
            missed.append(label)
    return missed


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("-")]
    n = int(a[0]) if a else 200
    seed = a[1] if len(a) > 1 else "hew"
    if "--break" in sys.argv:
        sys.exit(1 if teeth(n, seed, a[2] if len(a) > 2 else None) else 0)
    holes, tried = fuzz(n, seed, "-v" in sys.argv)
    for k, why, src in holes[:5]:
        print(f"── program {k}: {why}, and the prover disagrees\n{src}\n")
    print(f"{tried} falsehoods offered, {len(holes)} proved")
    sys.exit(1 if holes else 0)
