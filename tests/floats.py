#!/usr/bin/env python3
"""Floats: what is accepted, what is refused, and that everyone who works one
out gets the same bits.

    python3 tests/floats.py [MILLIONS] [SEED]

An operation is worked out by the interpreter, by C written here by hand, and
by C that hew's compiler wrote. The numbers are any bits at all, with those that
go wrong drawn often: both zeroes, the infinities, NaN, the smallest and the
largest of each sort, and pairs that nearly cancel. The suite does a tenth of a
million; ten is what the port of DOOM 3 asks for.
"""
import array
import os
import random
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                        # noqa: E402
import hewfloat as F                                               # noqa: E402
from hewast import ParseError, parse                               # noqa: E402
from hewrun import BUILTINS, Checker                               # noqa: E402

# Each operation: its name, what it takes, what it gives, as hew and as C.
OPS = []
for _w, _t, _c in (("f32", "f32", "float"), ("f64", "f64", "double")):
    _s = "f" if _w == "f32" else ""
    for _n, _o in (("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")):
        OPS.append((f"{_n}_{_w}", (_w, _w), _w, f"a {_o} b", f"a {_o} b"))
    for _n, _o in (("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="),
                   ("gt", ">"), ("ge", ">=")):
        OPS.append((f"{_n}_{_w}", (_w, _w), "u32",
                    f"if a {_o} b {{ 1 }} else {{ 0 }}", f"a {_o} b"))
    OPS += [(f"neg_{_w}", (_w,), _w, "-a", "-a"),
            (f"sqrt_{_w}", (_w,), _w, "sqrt(a)", f"sqrt{_s}(a)")]
    for _i, _ci in (("i8", "int8_t"), ("i16", "int16_t"), ("i32", "int32_t"),
                    ("i64", "int64_t"), ("u8", "uint8_t"),
                    ("u16", "uint16_t"), ("u32", "uint32_t"),
                    ("u64", "uint64_t")):
        OPS.append((f"{_i}_of_{_w}", (_w,), _i, f"{_i}(a)", f"to_{_i}(a)"))
        OPS.append((f"{_w}_of_{_i}", (_i,), _w, f"{_w}(a)", f"({_c})a"))
OPS += [("f64_of_f32", ("f32",), "f64", "f64(a)", "(double)a"),
        ("f32_of_f64", ("f64",), "f32", "f32(a)", "(float)a")]

SIZE = {"8": "B", "16": "H", "32": "I", "64": "Q"}
CTYPE = {"f32": "float", "f64": "double"}


def ctype(t):
    return CTYPE.get(t) or ("uint" if t[0] == "u" else "int") + t[1:] + "_t"


# ── the interpreter's answers, as bits ──────────────────────────────────

def signed(n, w):
    return n - (1 << w) if n >> w - 1 else n


def load(t, n):
    w = int(t[1:])
    return BUILTINS[f"{t}_from_bits"](n) if t[0] == "f" else \
        signed(n, w) if t[0] == "i" else n


def bits(t, v):
    return F.to_bits(v) if t[0] == "f" else int(v) & (1 << int(t[1:])) - 1


def interpreted(op):
    name, takes, gives, src, _ = op
    word = src.split()
    if len(takes) == 2 and word[0] == "a":
        return lambda a, b: F.arith(word[1], a, b)
    if len(takes) == 2:
        return {"==": lambda a, b: a == b, "!=": lambda a, b: a != b,
                "<": lambda a, b: a < b, "<=": lambda a, b: a <= b,
                ">": lambda a, b: a > b, ">=": lambda a, b: a >= b}[word[2]]
    return F.negate if src == "-a" else BUILTINS[src[:-3]]


# ── the numbers ─────────────────────────────────────────────────────────

EDGE = {
    32: [0, 1 << 31, 1, 0x80000001, 0x7FFFFF, 0x800000, 0x7F7FFFFF, 0xFF7FFFFF,
         0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001,
         0x3F800000, 0xBF800000, 0x3F800001, 0x3F7FFFFF, 0x4F000000,
         0xCF000000, 0x4F800000, 0x5F000000, 0x5F800000, 0x43000000,
         0x43800000, 0x4B7FFFFF, 0x4B800000, 0x4EFFFFFF],
    64: [0, 1 << 63, 1, (1 << 63) + 1, (1 << 52) - 1, 1 << 52,
         0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000,
         0x7FF8000000000000, 0xFFF8000000000000, 0x7FF0000000000001,
         0x3FF0000000000000, 0xBFF0000000000000, 0x3FF0000000000001,
         0x41DFFFFFFFC00000, 0x41E0000000000000, 0xC1E0000000000000,
         0x41F0000000000000, 0x43E0000000000000, 0xC3E0000000000000,
         0x43F0000000000000, 0x47EFFFFFE0000000, 0x47EFFFFFF0000000,
         0x3690000000000000, 0x36A0000000000000, 0x3810000000000000,
         0x380FFFFFC0000000, 0x3FB999999999999A],
}


def draw(r, t):
    w = int(t[1:])
    k = r.random()
    if t[0] != "f":
        n = r.getrandbits(w) >> r.randrange(w)
        return n if k < .5 else (1 << w) - 1 - n
    if k < .15:
        return r.choice(EDGE[w])
    if k < .25:                     # subnormal, or near it
        return r.getrandbits(w - 9 if w == 32 else w - 12) \
            | r.getrandbits(1) << w - 1
    if k < .6:                      # of an ordinary size
        m, e = (23, 127) if w == 32 else (52, 1023)
        return r.getrandbits(1) << w - 1 \
            | (e + r.randrange(-40, 40)) << m | r.getrandbits(m)
    return r.getrandbits(w)


def pair(r, op):
    a = draw(r, op[1][0])
    if len(op[1]) == 1:
        return a, 0
    if r.random() < .2:             # a neighbour, or its other sign
        w = int(op[1][0][1:])
        return a, (a + r.randrange(-3, 4)
                   ^ r.getrandbits(1) << w - 1) & (1 << w) - 1
    return a, draw(r, op[1][1])


# ── C ───────────────────────────────────────────────────────────────────

HAND = """#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TO(T, type, lo, hi) static type to_##T(long double x) { \\
    if (x != x) return 0; if (x <= (long double)(lo)) return lo; \\
    if (x >= (long double)(hi)) return hi; return (type)x; }
TO(i8, int8_t, INT8_MIN, INT8_MAX) TO(i16, int16_t, INT16_MIN, INT16_MAX)
TO(i32, int32_t, INT32_MIN, INT32_MAX) TO(i64, int64_t, INT64_MIN, INT64_MAX)
TO(u8, uint8_t, 0, UINT8_MAX) TO(u16, uint16_t, 0, UINT16_MAX)
TO(u32, uint32_t, 0, UINT32_MAX) TO(u64, uint64_t, 0, UINT64_MAX)
static uint32_t bits_float(float x) { uint32_t n; memcpy(&n, &x, 4);
    return x != x ? 0x7fc00000u : n; }
static uint64_t bits_double(double x) { uint64_t n; memcpy(&n, &x, 8);
    return x != x ? 0x7ff8000000000000u : n; }
"""


def functions(prefix):
    """The operations as C, all with one shape: two words in and one out."""
    out = ""
    for name, takes, gives, _, c in OPS:
        t = ctype(takes[0])
        out += f"static uint64_t {prefix}{name}(uint64_t p, uint64_t q) {{ " \
               f"{t} a, b; memcpy(&a, &p, sizeof a); memcpy(&b, &q, sizeof b);" \
               f" (void)b; {ctype(gives)} r = {c}; "
        out += f"return bits_{ctype(gives)}(r); }}\n" if gives[0] == "f" else \
            f"uint64_t n = 0; memcpy(&n, &r, sizeof r); return n; }}\n"
    return out


def driver(prefix):
    """Reads an operation's number, how many, and the pairs; writes answers."""
    names = ", ".join(prefix + op[0] for op in OPS)
    return functions(prefix) + f"""
static uint64_t (*const all[])(uint64_t, uint64_t) = {{ {names} }};
int main(void) {{ uint64_t h[2];
    while (fread(h, 8, 2, stdin) == 2) {{
        uint64_t *p = malloc(h[1] * 16);
        if (fread(p, 16, h[1], stdin) != h[1]) return 1;
        for (uint64_t i = 0; i < h[1]; i++)
            p[i] = all[h[0]](p[2 * i], p[2 * i + 1]);
        fwrite(p, 8, h[1], stdout); free(p); }}
    return 0; }}
"""


def program():
    """The same, in hew: the pairs come in as bytes and the answers go out."""
    def word(t, at):
        n = f"le64(xs, {at})"
        if t == "f64":
            return f"f64_from_bits({n})"
        if t == "f32":
            return f"f32_from_bits(Low32({n} & 4294967295))"
        w = int(t[1:])
        if t[0] == "u":
            return n if w == 64 else f"Low{w}({n} & {(1 << w) - 1})"
        return f"as_{t}({n})"

    def back(t, v):
        if t[0] == "f":
            return f"to_bits({v})"
        return v if t[0] == "u" else f"of_{t}({v})"
    src = """use io { Byte, read, write }
use bytes { read_all, put_low, le32, inside }
type Low8 = u8 where this <= 255
type Low16 = u16 where this <= 65535
type Low32 = u32 where this <= 4294967295
fn le64(xs: list<Byte>, at: u32) -> u64 requires inside(at, 8, len(xs)) uses { }
{ let lo: u64 = le32(xs, at); let hi: u64 = le32(xs, at + 4); hi * 4294967296 + lo }
"""
    for w in (8, 16, 32, 64):
        half, top = 1 << w - 1, (1 << w) - 1
        src += f"""type S{w} = i{w} where this >= {-half}
type U{w} = u{w} where this <= {top}
fn as_i{w}(n: u64) -> i{w} uses {{ }}
{{ let m = n & {top}; if m < {half} {{ S{w}(m) }} else {{ if m == {half} {{ {-half} }} else {{
   let k = {top} - m; let j = S{w}(k); -1 - j }} }} }}
fn of_i{w}(n: i{w}) -> u{w} uses {{ }}
{{ if n >= 0 {{ U{w}(n) }} else {{ let k = -1 - n; {top} - U{w}(k) }} }}
"""
    for name, takes, gives, body, _ in OPS:
        ps = ", ".join(f"{p}: {t}" for p, t in zip("ab", takes))
        src += f"fn {name}({ps}) -> {gives} uses {{ }} {{ {body} }}\n"
    arms = "0"
    for i, (name, takes, gives, _, _) in reversed(list(enumerate(OPS))):
        call = ", ".join(word(t, "at" if k == 0 else "at + 8")
                         for k, t in enumerate(takes))
        src += f"fn do_{name}(xs: list<Byte>, at: u32) -> u64\n" \
               f"    requires inside(at, 16, len(xs)) uses {{ }}\n" \
               f"{{ {back(gives, f'{name}({call})')} }}\n"
    n = len(OPS)
    # A tree of choices: a chain of them is one deep expression.

    def pick(lo, hi):
        if hi - lo == 1:
            return f"do_{OPS[lo][0]}(xs, at)"
        m = (lo + hi) // 2
        return f"if op < {m} {{ {pick(lo, m)} }} else {{ {pick(m, hi)} }}"
    src += f"""fn answer(op: u32, xs: list<Byte>, at: u32) -> u64
    requires inside(at, 16, len(xs)) uses {{ }}
{{ {pick(0, n)} }}
fn main() -> u8
    uses {{ io.read, io.write, clock.deadline }}
{{
    let xs = read_all().bytes;
    let out: list<Byte> = [];
    let at: u32 = 0;
    while inside(at, 24, len(xs)) && len(out) < 4000000000
        invariant at <= len(xs)
        decreases len(xs) - at
    {{ put_low(out, answer(le32(xs, at), xs, at + 8), 8); at = at + 24 }};
    write(out, 0, len(out));
    0
}}
"""
    return src


def build(folder):
    """What was compiled: by hand, and by hew."""
    hand, hew = (os.path.join(folder, x) for x in ("hand", "hew"))
    # Baseline x86-64 has no fused multiply-add, and so nothing to turn off.
    subprocess.run(["cc", "-O1", "-std=gnu11", "-ffp-contract=off", "-w",
                    "-x", "c", "-", "-o", hand, "-lm"], check=True, text=True,
                   input=HAND + driver("c_"))
    path = os.path.join(folder, "floats.hew")
    with open(path, "w", encoding="utf-8") as f:
        f.write(program())
    hewc.build(path, "main", hew)
    return hand, hew


def compare(hand, hew, n, seed, interpret=True):
    """`n` operations by each. What differs, as text: nothing, one hopes."""
    r = random.Random(seed)
    each, wrong = max(1, n // len(OPS)), []
    for k, op in enumerate(OPS):
        ps = [pair(r, op) for _ in range(each)]
        flat = array.array("Q", [x for p in ps for x in p])
        a = array.array("Q", subprocess.run(
            [hand], input=struct.pack("<QQ", k, each) + flat.tobytes(),
            capture_output=True, check=True).stdout)
        rows = array.array("Q", [x for p, q in ps for x in (k, p, q)])
        b = array.array("Q", subprocess.run(
            [hew], input=rows.tobytes(), capture_output=True,
            check=True).stdout)
        if len(a) != each or len(b) != each:
            wrong.append(f"{op[0]}: {len(a)} and {len(b)} answers of {each}")
            continue
        does = interpreted(op)
        for i, p in enumerate(ps):
            c = a[i]
            if interpret:
                got = does(*(load(t, x & (1 << int(t[1:])) - 1)
                             for t, x in zip(op[1], p)))
                c = bits(op[2], got)
            if not a[i] == b[i] == c:
                wrong.append(f"{op[0]}({p[0]:x}, {p[1]:x}): by hand {a[i]:x}, "
                             f"compiled {b[i]:x}, interpreted {c:x}")
    return wrong, each * len(OPS)


# ── literals ────────────────────────────────────────────────────────────

LITERALS = ["0.0", "0.1", "0.5", "1.0e-6", "3.14159265358979323846",
            "16777217.0", "0.000000000000000000000000000000000000000000001",
            "1.17549435e-38", "3.40282346e38", "1.0e-40", "1.4e-45", "0.7e-45",
            "0.70710678118654752440", "33554433.0", "9007199254740993.0",
            # Halfway between two f32s to anyone who reads an f64 first.
            "1.00000005960464477539062500000000001", "1_000.2_5"]


def literals(seed=0, n=300):
    """gcc reads each as hew does, in both widths."""
    r = random.Random(seed)
    texts = LITERALS + [
        f"{r.randrange(10 ** r.randrange(1, 12))}.{r.randrange(10 ** 9):09}"
        f"e{r.randrange(-40, 28)}" for _ in range(n)]
    src = HAND + "int main(void) {\n" + "".join(
        f'printf("%x %lx\\n", bits_float({t}f), bits_double({t}));\n'
        for t in (x.replace("_", "") for x in texts)) + "return 0; }\n"
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "l")
        subprocess.run(["cc", "-w", "-x", "c", "-", "-o", exe, "-lm"],
                       input=src, text=True, check=True)
        got = subprocess.run([exe], capture_output=True, text=True).stdout
    want = [f"{F.to_bits(F.literal(t + 'f')):x} {F.to_bits(F.literal(t)):x}"
            for t in texts]
    return [f"{t}: gcc {g}, hew {w}"
            for t, g, w in zip(texts, got.split("\n"), want) if g != w]


# ── what is accepted, and what is refused ───────────────────────────────

GOOD = {
    "both widths, each by itself":
        "fn f(a: f32, b: f64) -> f64 uses { } { f64(a * 2.0f) * b - 0.5 }",
    "an alias of a float":
        "type M = f32\nfn f(a: M) -> f32 uses { } { -a / 3.0f }",
    "a record that holds one, in a clause about something else":
        "type P = { x: f32, n: u32 }\nfn f(p: &mut P) -> bool "
        "ensures p.n == old(p.n) uses { } { p.x = sqrt(p.x); true }",
    "a list of them, and its length":
        "fn f(xs: list<f32>) -> f32 requires len(xs) > 2 uses { } "
        "{ xs[0] + xs[2] }",
    "a loop that may end early on one":
        "fn f(a: f32) -> f32 uses { clock.deadline } { let i: u32 = 0; let x = a; "
        "while i < 9 && x > 1.0f invariant i <= 9 decreases 9 - i "
        "{ x = x / 2.0f; i = i + 1 }; x }",
    "an integer of its type, and no wider":
        "fn f(a: f64) -> u32 ensures result <= 255 uses { } { u8(a) }",
    "a choice, and a value in a map":
        "type V = { x: f32 }\nfn f(m: map<u32, V>, b: bool) -> f32 uses { } "
        "{ if b && has(m, 3) { m[3].x } else { 1.5f } }",
}
BAD = {
    "two widths at once": (
        "fn f(a: f32, b: f64) -> f64 uses { } { a + b }", "Convert one"),
    "a literal of the other width": (
        "fn f(a: f32) -> f32 uses { } { a * 0.5 }", "ends in `f`"),
    "an integer among them": (
        "fn f(a: f32, n: u32) -> f32 uses { } { a + n }", "Convert one"),
    "a whole literal": ("fn f(a: f32) -> f32 uses { } { a + 1 }", "Convert one"),
    "a remainder": ("fn f(a: f32) -> f32 uses { } { a % 2.0f }", "wants integers"),
    "one in a precondition": (
        "fn f(a: f32) -> f32 requires a > 0.0f uses { } { a }",
        "a specification reads"),
    "one in a postcondition": (
        "fn f(a: f32) -> f32 ensures result == a uses { } { a }",
        "a specification reads"),
    "one in an invariant": (
        "fn f(a: f32) -> u32 uses { clock.deadline } { let i: u32 = 0; while i < 3 "
        "invariant a < 1.0f, i <= 3 decreases 3 - i { i = i + 1 }; i }",
        "a specification reads"),
    "one in a fact": (
        "fact f(a: f32) -> bool { a < 1.0f }", "a specification reads"),
    "one in a `where`": (
        "type P = { x: f32 } where x < 1.0f\nfn f() -> bool uses { } { true }",
        "a specification reads"),
    "one in a refinement": (
        "type P = f32 where this < 1.0f\nfn f() -> bool uses { } { true }",
        "a specification reads"),
    "one in a quantifier": (
        "fn f(xs: list<f32>) -> bool requires all x in xs :: x > 0.0f "
        "uses { clock.deadline } { true }", "a specification reads"),
    "one as a measure": (
        "fn f(a: f32) -> bool uses { clock.deadline } { let x = a; "
        "while x > 1.0f invariant true decreases x { x = x / 2.0f }; true }",
        "a measure is an integer"),
    "one as the measure of a recursion": (
        "fn f(a: f32) -> bool decreases a uses { clock.deadline } "
        "{ if a > 1.0f { f(a / 2.0f) } else { true } }", "decreases"),
    "== of records that hold one": (
        "type P = { x: f32 }\nfn f(p: P, q: P) -> bool uses { } { p == q }",
        "holds a float"),
    "== of lists of what holds one": (
        "type P = { x: f64 }\ntype Q = { ps: list<P> }\n"
        "fn f(p: list<Q>, q: list<Q>) -> bool uses { } { p != q }",
        "holds a float"),
    "== of them in a clause": (
        "type P = { x: f32 }\nfn f(p: &mut P) -> bool ensures p == old(p) "
        "uses { } { true }", "holds a float"),
    "`in` a list of them": (
        "fn f(a: f32, xs: list<f32>) -> bool uses { } { a in xs }",
        "holds a float"),
    "one as a key": (
        "fn f(m: map<f32, u32>) -> bool uses { } { true }", "the keys of"),
    "one as an index": (
        "type C = { v: u32 }\nfn f(a: f32, xs: list<C>) -> u32 uses { } "
        "{ xs[a].v }", "a list index"),
    "a conversion of an integer to one": (
        "fn f(n: u64) -> u32 uses { } { u32(n) }", "is a construction"),
    "a conversion to what it is": (
        "fn f(a: f32) -> f32 uses { } { f32(a) }", "other width"),
    "a conversion in a clause": (
        "fn f(a: f32) -> u32 ensures result == u32(a) uses { } { u32(a) }",
        "specification"),
    "a function of the name of one": (
        "fn sqrt(a: f32) -> f32 uses { } { a }", "shadows a builtin"),
}
UNREAD = {"1.0e99f": "past the largest", "1.0e999": "past the largest",
          "1.5x": "not a number", "1.0e": "not a number",
          "1.0ff": "not a number"}


def words(case):
    """What the checker and the prover say of each."""
    import hewvc

    def errors(src):
        c = Checker(parse(src, "<f>"), "<f>")
        return c, c.check()
    for says, src in GOOD.items():
        c, e = errors(src)
        ks = {o.result.kind for o in hewvc.verify(c, workers=1)} if not e else e
        case(f"floats: {says}: is proved", not e and ks <= {"PROVED"},
             f"{e or ks}")
    for says, (src, want) in BAD.items():
        _, e = errors(src)
        case(f"floats: {says}: is refused", any(want in x for x in e), f"{e}")
    for text, want in UNREAD.items():
        try:
            parse(f"fn f() -> f32 uses {{ }} {{ {text} }}", "<f>")
            got = "it was read"
        except ParseError as x:
            got = str(x)
        case(f"floats: {text}: is refused", want in got, got)


def check(case, n=100_000, seed="suite"):
    """All of it, for the suite."""
    words(case)
    wrong = literals()
    case("floats: a literal is what gcc reads", not wrong, "; ".join(wrong[:3]))
    with tempfile.TemporaryDirectory() as d:
        hand, hew = build(d)
        wrong, did = compare(hand, hew, n, seed)
        case(f"floats: {did} operations agree to the bit, three ways",
             not wrong, f"{len(wrong)}: " + "; ".join(wrong[:3]))
        # And it can find something: C that may fuse, or hurry.
        odd = os.path.join(d, "odd")
        subprocess.run(["cc", "-O2", "-Ofast", "-w", "-x", "c", "-", "-o", odd,
                        "-lm"], input=HAND + driver("c_"), text=True, check=True)
        wrong, _ = compare(odd, hew, 20_000, seed, False)
        case("floats: C that hurries is caught", bool(wrong))


def main(argv):
    n = float(argv[1]) if len(argv) > 1 else 10
    seed = argv[2] if len(argv) > 2 else "1"
    with tempfile.TemporaryDirectory() as d:
        hand, hew = build(d)
        wrong, did, i = [], 0, 0
        while did < n * 1e6 and not wrong:
            wrong, k = compare(hand, hew, 500_000, f"{seed}:{i}")
            did, i = did + k, i + 1
            print(f"\r{did / 1e6:.1f} of {n:g} million", end="", flush=True)
    print(f"\n{len(wrong)} differ")
    for x in wrong[:20]:
        print(" ", x)
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
