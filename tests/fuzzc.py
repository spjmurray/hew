#!/usr/bin/env python3
"""Law 6, for the third implementation: compiled code means what the
interpreter means.

    python3 tests/fuzzc.py [N] [SEED] [-v]
    python3 tests/fuzzc.py N SEED --break      show it can find something

Generates programs that lean on what C gets wrong — copies, nested lists,
writes through `&mut` between operands, mixed signs and widths. Each runs
in the interpreter, which traps on anything undefined; if it finishes, the
compiled program must print the same line, with the address and
undefined-behaviour sanitisers watching.

The proof is skipped here and nowhere else: a run the interpreter
completes has met every obligation on that input.
"""
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                        # noqa: E402
from hewast import parse  # noqa: E402
from hewrun import Checker, HewError, Interp, Interrupted          # noqa: E402

LIB = """
type Low = u32 where this <= 60
type In  = { v: Low }
type Row = { cs: list<In>, tag: u32 }
type Out = { a: In, b: In, c: u32, n: i32, s: u8, w: u64, r: Row,
             rows: list<Row>, ns: list<u32> }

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
fn same(r: Row) -> Row uses { } { r }
fn swap(r: &mut Row, k: u32) -> u32 requires k <= 60 uses { }
{ let was = len(r.cs); r = Row { cs: [In { v: Low(k) }], tag: was }; was }
fn push(cs: &mut list<In>, k: u32) -> u32 requires k <= 60 uses { }
{ cs = append(cs, In { v: Low(k) }); len(cs) }
fn setn(n: &mut u32, k: u32) -> u32 uses { } { let was = n; n = k; was }
fn head(r: &mut Row, k: u32) -> u32 requires k <= 60, len(r.cs) > 0 uses { }
{ r.cs[0].v = Low(k); len(r.cs) }
"""


class Gen:
    def __init__(self, r):
        self.r, self.k, self.depth = r, 0, 0
        self.nums, self.ins, self.rows = ["x", "y"], [], []

    def pick(self, *fs):
        return self.r.choice(fs)()

    def lit(self):
        return str(self.r.choice([0, 1, 2, 3, 7, 40, 59]))

    def inplace(self):
        return self.r.choice(["o.a", "o.b", "p.a", "p.b"] + self.ins)

    def rowplace(self):
        return self.r.choice(["o.r", "p.r", "o.rows[0]", "p.rows[0]"] + self.rows)

    def num(self, d=2):
        """A u32, always small enough that sums of a few cannot overflow."""
        if d == 0:
            return self.pick(self.lit, lambda: self.r.choice(self.nums),
                             lambda: self.inplace() + ".v")
        a = lambda: self.num(d - 1)                                # noqa: E731
        return self.pick(
            self.lit, lambda: self.r.choice(self.nums),
            lambda: self.inplace() + ".v", lambda: "o.c", lambda: "p.c",
            lambda: f"(({a()} + {a()}) % 61)",
            lambda: f"({a()} * {self.lit()} % 61)",
            lambda: f"({a()} / {self.r.randint(1, 9)})",
            lambda: f"(twice({a()}) % 61)",
            lambda: f"min({a()}, {a()})", lambda: f"max({a()}, {a()})",
            lambda: f"(shl({a()}, {self.r.choice([0, 1, 31, 32])}) % 61)",
            lambda: f"shr({a()}, {self.lit()})", lambda: f"popcount({a()})",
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
            lambda: f"Row {{ cs: [In {{ v: {self.small()} }}], tag: 1 }}",
            lambda: f"Row {{ cs: append({self.rowplace()}.cs, {self.inplace()}),"
                    f" tag: 2 }}",
            lambda: f"(if {self.cond()} {{ {self.rowplace()} }} else "
                    f"{{ grow({self.rowplace()}, 5) }})")

    def stmt(self):
        def let(pool, value):
            n, v = self.name(), value()
            pool.append(n)
            return f"let {n} = {v};"

        def loop():
            i = self.name()
            return (f"let {i} = 0; while {i} < {self.r.randint(1, 4)} "
                    f"invariant true decreases 9 - {i} "
                    f"{{ {self.body(3)} {i} = {i} + 1 }};")
        opts = [
            lambda: let(self.nums, self.num), lambda: let(self.ins, self.inplace),
            lambda: let(self.rows, self.row),
            lambda: f"{self.inplace()}.v = {self.small()};",
            lambda: f"{self.r.choice('op')}.c = {self.num()};",
            lambda: f"{self.r.choice('op')}.n = {self.signed()};",
            lambda: f"o.w = o.w + {self.num()};", lambda: "o.s = 200;",
            lambda: f"{self.rowplace()}.cs[0].v = {self.small()};",
            lambda: f"o.r = {self.row()};", lambda: f"p.r = {self.row()};",
            lambda: f"o.rows = append(o.rows, {self.row()});",
            lambda: "o.rows = append(o.rows, o.rows[0]);",
            lambda: f"o.ns = append(o.ns, {self.num()});",
            lambda: "p = o;", lambda: "o = p;",
            lambda: f"{{ let {self.r.choice(self.nums)} = {self.num()}; "
                    f"o.c = {self.num()}; }};",
            lambda: f"{self.num()};"]
        if self.depth < 2:
            opts += [loop, lambda: f"if {self.cond()} {{ {self.body(2)} o.c = "
                                   f"{self.num()} }} else {{ {self.body(2)} "
                                   f"o.c = {self.num()} }};"]
        return self.pick(*opts)

    def body(self, n):
        keep = self.nums[:], self.ins[:], self.rows[:]
        self.depth += 1
        out = " ".join(self.stmt() for _ in range(self.r.randint(1, n)))
        self.depth -= 1
        self.nums, self.ins, self.rows = keep
        return out

    def program(self):
        body = "\n    ".join(self.stmt() for _ in range(self.r.randint(3, 10)))
        row = "Row { cs: [In { v: Low(3) }, In { v: Low(8) }], tag: 0 }"
        return LIB + f"""
fn go(x: u32, y: u32) -> Out
    requires x <= 60, y <= 60
    uses {{ clock.deadline }}
{{
    let o = Out {{ a: In {{ v: Low(x) }}, b: In {{ v: Low(1) }}, c: y, n: -7,
                  s: 3, w: 5000000000, r: {row},
                  rows: [{row}], ns: [x, 2] }};
    let p = o;
    {body}
    {self.r.choice('op')}
}}
"""


SAN = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]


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
                        exe], input=csrc, text=True, capture_output=True)
    if b.returncode:
        return "DISAGREE", "does not compile: " + b.stderr[:800]
    g = subprocess.run([exe, *map(str, args)], text=True, capture_output=True)
    got = g.stdout.strip()
    if g.returncode or got != want:
        return "DISAGREE", f"want {want}\ngot  {got}\n{g.stderr[:1500]}"
    return "agree", ""


def fuzz(n, seed, verbose=False):
    tally, bad, why = {}, [], {}
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(n):
            r = random.Random(f"{seed}/{i}")
            src = Gen(r).program()
            verdict, detail = one(src, (r.randint(0, 60), r.randint(0, 60)), tmp)
            tally[verdict] = tally.get(verdict, 0) + 1
            if verdict == "DISAGREE":
                bad.append((i, src, detail))
            elif detail:
                k = verdict + ": " + detail.split(": ", 1)[-1][:90]
                why[k] = why.get(k, 0) + 1
    if verbose:
        for k, v in sorted(why.items(), key=lambda x: -x[1])[:12]:
            print(f"  {v:4} {k}")
    return tally, bad


def breakages():
    """Backends broken on purpose, one property at a time."""
    E = hewc.Emitter

    def shallow(self, dst, v, ty):
        self.out.append(f"{dst} = {v.c};")

    def unpinned(self, n):
        return False

    def unsigned(t):
        return False
    return [("copies are shallow", E, "own", shallow),
            ("operands are not pinned", E, "impure", unpinned),
            ("mixed signs are not widened", hewc, "signed_op", unsigned)]


def main(argv):
    pos = [a for a in argv if not a.startswith("-")]
    n = int(pos[0]) if pos else 100
    seed = pos[1] if len(pos) > 1 else "0"
    if "--break" in argv:
        blind = 0
        for label, obj, attr, fn in breakages():
            keep = getattr(obj, attr)
            setattr(obj, attr, fn)
            try:
                _, bad = fuzz(n, seed)
            finally:
                setattr(obj, attr, keep)
            print(f"  {'found' if bad else 'MISSED'}  {label} ({len(bad)})")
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
