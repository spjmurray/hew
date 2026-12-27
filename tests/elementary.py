#!/usr/bin/env python3
"""std/float.hew: how far each function strays, that the interpreter and the
compiled program give the same bits, and every special case.

    python3 tests/elementary.py [MILLIONS] [SEED]   random arguments, by function
    python3 tests/elementary.py --all [NAME ...]    every f32, for each of one
    python3 tests/elementary.py --table             remake elementary_hard.txt

The truth is libquadmath's, worked out in C. The suite also reads
`elementary_hard.txt`: arguments found to be hard, each with the bits hew must
give and the true value as two f64s, made with mpmath by `--table`. So the
bits are held still from one machine to the next without mpmath being wanted.
`--all` takes about a quarter of an hour of eight threads.
"""
import array
import math
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                        # noqa: E402
from hewrun import Interp                                          # noqa: E402
from hewmod import program                                         # noqa: E402

TABLE = os.path.join(ROOT, "tests", "elementary_hard.txt")
# How far each may stray, in units in the last place of the true value.
BOUND32 = 0.51
BOUND64 = {"sin": 1, "cos": 1, "exp": 1, "log": 1, "atan": 1, "tan": 2,
           "asin": 2, "acos": 2, "atan2": 2, "pow": 2}
UNARY = ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "floor",
         "ceil", "trunc", "abs"]
BINARY = ["atan2", "pow", "fmod", "ldexp"]
EXACT = {"floor", "ceil", "trunc", "abs", "fmod", "ldexp"}


class Op:
    def __init__(self, fn, width, part=None):
        self.fn, self.width, self.part = fn, width, part
        self.call = fn + ("_" if fn == "atan2" else "") + str(width)
        self.name = self.call + (f".{part}" if part else "")
        self.arity = 2 if fn in BINARY else 1
        # What it is the same function as.
        self.true = {"sin": "sin", "cos": "cos"}.get(part, fn)
        self.bound = 0 if self.true in EXACT else \
            BOUND32 if width == 32 else BOUND64[self.true]


OPS = [Op(f, w) for w in (32, 64) for f in UNARY + BINARY] + \
      [Op("sincos", w, p) for w in (32, 64) for p in ("sin", "cos")]
BY_NAME = {o.name: i for i, o in enumerate(OPS)}


# ── the program that is measured ────────────────────────────────────────

def source():
    """In hew: an operation and two words of bits in, a word of bits out."""
    names = sorted({o.call for o in OPS})
    src = f"""use io {{ Byte, read, write }}
use bytes {{ read_all, put_low, le32, inside }}
use float {{ {", ".join(names)} }}
type Low32 = u32 where this <= 4294967295
type S32 = i32 where this >= -2147483648
fn le64(xs: list<Byte>, at: u32) -> u64 requires inside(at, 8, len(xs)) uses {{ }}
{{ let lo: u64 = le32(xs, at); let hi: u64 = le32(xs, at + 4); hi * 4294967296 + lo }}
fn single(n: u64) -> f32 uses {{ }}
{{ f32_from_bits(Low32(n % 4294967296)) }}
fn signed(n: u64) -> i32 uses {{ }}
{{ let m = n % 4294967296; if m < 2147483648 {{ S32(m) }} else {{ if m == 2147483648 {{ -2147483648 }} else {{
   let k = 4294967295 - m; let j = S32(k); -1 - j }} }} }}
"""
    for i, o in enumerate(OPS):
        t = "single(a)" if o.width == 32 else "f64_from_bits(a)"
        u = "single(b)" if o.width == 32 else "f64_from_bits(b)"
        if o.fn == "ldexp":
            u = "signed(b)"
        args = f"{t}, {u}" if o.arity == 2 else t
        call = f"{o.call}({args})"
        if o.part:
            call = f"{{ let r = {call}; to_bits(r.{o.part}) }}"
        else:
            call = f"to_bits({call})"
        src += f"fn do{i}(a: u64, b: u64) -> u64 uses {{ clock.deadline }}\n" \
               f"{{ let n: u64 = {call}; n }}\n"

    def pick(lo, hi):
        if hi - lo == 1:
            return f"do{lo}(a, b)"
        m = (lo + hi) // 2
        return f"if op < {m} {{ {pick(lo, m)} }} else {{ {pick(m, hi)} }}"
    src += f"""fn answer(op: u32, a: u64, b: u64) -> u64 uses {{ clock.deadline }}
{{ {pick(0, len(OPS))} }}
fn main() -> u8
    uses {{ io.read, io.write, clock.deadline }}
{{
    let xs = read_all().bytes;
    let out: list<Byte> = [];
    let at: u32 = 0;
    while inside(at, 24, len(xs)) && len(out) < 4000000000
        invariant at <= len(xs)
        decreases len(xs) - at
    {{
        put_low(out, answer(le32(xs, at), le64(xs, at + 8), le64(xs, at + 16)), 8);
        at = at + 24
    }};
    write(out, 0, len(out));
    0
}}
"""
    return src


# ── the truth, and glibc ────────────────────────────────────────────────

C_HEAD = """#define _GNU_SOURCE
#include <math.h>
#include <quadmath.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static double d_of(uint64_t n) { double x; memcpy(&x, &n, 8); return x; }
static float f_of(uint64_t n) { uint32_t m = n; float x; memcpy(&x, &m, 4); return x; }
static uint64_t d_bits(double x) { uint64_t n; memcpy(&n, &x, 8);
    return x != x ? 0x7ff8000000000000u : n; }
static uint64_t f_bits(float x) { uint32_t n; memcpy(&n, &x, 4);
    return x != x ? 0x7fc00000u : n; }
"""


# A true value this small is given times 2^SCALE, or its second f64 would be
# nothing: its first is then no subnormal.
SMALL, SCALE = 2.0 ** -900, 600


def reference_c():
    """For each record: the true value as two f64s, the true value rounded once
       to the width asked, and what glibc says at that width."""
    cases = ""
    for i, o in enumerate(OPS):
        x = "f_of(r[1])" if o.width == 32 else "d_of(r[1])"
        y = "f_of(r[2])" if o.width == 32 else "d_of(r[2])"
        if o.fn == "ldexp":
            y = "(int32_t)r[2]"
        args = "a, b" if o.arity == 2 else "a"
        base = {"abs": "fabs"}.get(o.true, o.true)
        s = "f" if o.width == 32 else ""
        t = "float" if o.width == 32 else "double"
        bits = "f_bits" if o.width == 32 else "d_bits"
        second = "" if o.arity == 1 else \
            f"__typeof__({y}) b = {y}; "
        cases += f"case {i}: {{ {t} a = {x}; {second}" \
                 f"q = {base}q({args}); cr = {bits}(({t})q); " \
                 f"libc = {bits}({base}{s}({args})); break; }}\n"
    wide = ", ".join(str(int(o.width == 64 and o.true not in EXACT))
                     for o in OPS)
    return C_HEAD + f"#define SCALE {SCALE}\n" \
        f"static const char wide[] = {{ {wide} }};\n" + """
int main(void) { uint64_t r[3];
    while (fread(r, 8, 3, stdin) == 3) {
        __float128 q = 0; uint64_t cr = 0, libc = 0, out[4];
        switch (r[0]) {
""" + cases + """        }
        if (wide[r[0]] && fabsq(q) < 0x1p-900Q) q = scalbnq(q, SCALE);
        double hi = (double)q;
        double lo = hi - hi == 0 ? (double)(q - hi) : 0;
        out[0] = d_bits(hi); out[1] = d_bits(lo); out[2] = cr; out[3] = libc;
        fwrite(out, 8, 4, stdout); }
    return 0; }
"""


def cc(src, out, extra=()):
    subprocess.run(["cc", "-O2", "-std=gnu11", "-ffp-contract=off", "-w", "-x",
                    "c", "-", "-o", out, *extra], input=src, text=True,
                   check=True)


def build(folder, reference=True):
    path = os.path.join(folder, "elementary_run.hew")
    with open(path, "w", encoding="utf-8") as f:
        f.write(source())
    hew = os.path.join(folder, "hew")
    hewc.build(path, "main", hew)
    ref = os.path.join(folder, "ref")
    if reference:
        cc(reference_c(), ref, ["-lquadmath", "-lm"])
    return path, hew, ref


def run(exe, rows, per):
    flat = array.array("Q", [x for row in rows for x in row])
    out = array.array("Q", subprocess.run(
        [exe], input=flat.tobytes(), capture_output=True, check=True).stdout)
    if len(out) != per * len(rows):
        raise RuntimeError(f"{len(out)} words for {len(rows)} rows")
    return out


def compiled(hew, rows):
    return run(hew, [(op, a, b) for op, a, b in rows], 1)


# ── units in the last place ─────────────────────────────────────────────

def double(n):
    return struct.unpack("<d", struct.pack("<Q", n))[0]


def bits64(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def value(width, n):
    return double(n) if width == 64 else \
        struct.unpack("<f", struct.pack("<I", n))[0]


def bits(width, x):
    if x != x:
        return 0x7FF8000000000000 if width == 64 else 0x7FC00000
    return bits64(x) if width == 64 else \
        struct.unpack("<I", struct.pack("<f", x))[0]


def ulps(width, got, hi, lo, cr):
    """How far `got`, as bits, is from the true value hi + lo, whose rounding is
       `cr`. An answer that should be a NaN, an infinity or a nothing must be
       that one exactly."""
    if got == cr:
        if hi == 0 or math.isinf(hi) or hi != hi:
            return 0.0
    g = value(width, got)
    if g != g or hi != hi or math.isinf(hi) or math.isinf(g):
        return 0.0 if got == cr else math.inf
    digits, least = (24, -126) if width == 32 else (53, -1022)
    if width == 64 and abs(value(64, cr)) < SMALL:  # hi and lo are scaled
        g, least = math.ldexp(g, SCALE), least + SCALE
    if hi == 0:
        return 0.0 if got == cr else math.inf
    m, e = math.frexp(abs(hi))
    if m == 0.5 and lo != 0 and (lo < 0) == (hi > 0):
        e -= 1                  # just under a power of two
    unit = max(e - 1, least) - (digits - 1)
    return abs(math.ldexp((g - hi) - lo, -unit))


# ── arguments ───────────────────────────────────────────────────────────

SPECIAL = {
    64: [0.0, -0.0, math.inf, -math.inf, math.nan, 1.0, -1.0, 0.5, -0.5, 2.0,
         -2.0, 3.0, -3.0, 2.5, -2.5, 5e-324, -5e-324, 2.2250738585072009e-308,
         2.2250738585072014e-308, 1.7976931348623157e308,
         -1.7976931348623157e308, 4503599627370495.5, -4503599627370495.5,
         9007199254740991.0, 9007199254740993.0, 1e300, -1e300,
         0.7853981633974483, 1.5707963267948966, 3.141592653589793,
         0.9999999999999999, 1.0000000000000002, -0.9999999999999999,
         -1.0000000000000002, 709.782712893384, 709.7827128933841,
         -745.1332191019411, -745.1332191019412, 1048576.0, 1074.0, -1074.0,
         1023.0, -1022.0],
    32: [0.0, -0.0, math.inf, -math.inf, math.nan, 1.0, -1.0, 0.5, -0.5, 2.0,
         -2.0, 3.0, -3.0, 2.5, -2.5, 1.401298464324817e-45,
         -1.401298464324817e-45, 1.1754942106924411e-38,
         1.1754943508222875e-38, 3.4028234663852886e38,
         -3.4028234663852886e38, 8388607.5, -8388607.5, 16777215.0, 16777216.0,
         0.9999999403953552, 1.0000001192092896, -0.9999999403953552,
         -1.0000001192092896, 88.72283172607422, 88.72283935546875,
         -103.97207641601562, -103.9720840454101, 524288.0, 149.0, -149.0,
         127.0, -126.0],
}


def draw(r, width):
    """Bits: any at all, ordinary sizes, near the hard places, or special."""
    k = r.random()
    m, e = (23, 127) if width == 32 else (52, 1023)
    sign = r.getrandbits(1) << width - 1
    if k < .05:
        return bits(width, r.choice(SPECIAL[width]))
    if k < .25:
        return r.getrandbits(width)
    if k < .40:                 # near a small multiple of pi/4
        x = r.randrange(-40, 41) * (math.pi / 4)
        return bits(width, x) + r.randrange(-64, 65) & (1 << width) - 1
    if k < .55:                 # near 1
        return sign | (e << m) + r.randrange(-1 << m - 3, 1 << m - 3)
    if k < .75:
        return sign | (e + r.randrange(-8, 8)) << m | r.getrandbits(m)
    return sign | (e + r.randrange(-40, 40)) << m | r.getrandbits(m)


def arguments(r, op):
    a = draw(r, op.width)
    if op.arity == 1:
        return a, 0
    if op.fn == "ldexp":
        return a, r.choice([r.randrange(-2200, 2200), r.randrange(-60, 60),
                            r.getrandbits(32) - (1 << 31),
                            -(1 << 31), (1 << 31) - 1]) & 0xFFFFFFFF
    b = draw(r, op.width)
    k = r.random()
    if op.fn == "pow" and k < .6:
        # Within range: a base, and an exponent that does not take it out.
        x = abs(value(op.width, a))
        if 0 < x < math.inf and x != 1:
            top = 710 if op.width == 64 else 90
            y = r.uniform(-top, top) / math.log(x)
            if k < .15:
                y = float(round(max(-1e6, min(1e6, y))))
                a |= r.getrandbits(1) << op.width - 1
            if abs(y) < 1e38:
                return a, bits(op.width, y)
    if op.fn == "fmod" and k < .5:
        w = op.width
        b = (a & (1 << w - 1) - 1) - (r.getrandbits(w - 2) >> r.randrange(w - 2))
        b = max(b, 1)
    return a, b


def edges():
    """Every special value, and every pair of them."""
    rows = []
    for i, o in enumerate(OPS):
        vs = [bits(o.width, x) for x in SPECIAL[o.width]]
        if o.fn == "ldexp":
            ns = [0, 1, -1, 52, -52, 127, -127, 149, -149, 300, -300, 1023,
                  -1074, 2100, -2100, (1 << 31) - 1, -(1 << 31)]
            rows += [(i, a, n & 0xFFFFFFFF) for a in vs for n in ns]
        elif o.arity == 2:
            rows += [(i, a, b) for a in vs for b in vs]
        else:
            rows += [(i, a, 0) for a in vs]
    return rows


# What C99 Annex F says, written out: the arguments, and the answer.
INF, NAN, PI = math.inf, math.nan, math.pi
ANNEX_F = {
    "sin": [(0.0, 0.0), (-0.0, -0.0), (INF, NAN), (-INF, NAN), (NAN, NAN)],
    "cos": [(0.0, 1.0), (-0.0, 1.0), (INF, NAN), (-INF, NAN), (NAN, NAN)],
    "tan": [(0.0, 0.0), (-0.0, -0.0), (INF, NAN), (NAN, NAN)],
    "asin": [(0.0, 0.0), (-0.0, -0.0), (2.0, NAN), (-INF, NAN), (NAN, NAN)],
    "acos": [(1.0, 0.0), (2.0, NAN), (-2.0, NAN), (INF, NAN), (NAN, NAN),
             (-1.0, PI), (0.0, PI / 2)],
    "atan": [(0.0, 0.0), (-0.0, -0.0), (INF, PI / 2), (-INF, -PI / 2),
             (NAN, NAN)],
    "exp": [(0.0, 1.0), (-0.0, 1.0), (-INF, 0.0), (INF, INF), (NAN, NAN)],
    "log": [(0.0, -INF), (-0.0, -INF), (1.0, 0.0), (-1.0, NAN), (-INF, NAN),
            (INF, INF), (NAN, NAN)],
    "floor": [(-0.0, -0.0), (0.5, 0.0), (-0.5, -1.0), (INF, INF), (NAN, NAN)],
    "ceil": [(-0.0, -0.0), (0.5, 1.0), (-0.5, -0.0), (-INF, -INF), (NAN, NAN)],
    "trunc": [(-0.0, -0.0), (0.5, 0.0), (-0.5, -0.0), (-2.5, -2.0)],
    "abs": [(-0.0, 0.0), (-INF, INF), (NAN, NAN)],
    "atan2": [(0.0, -0.0, PI), (-0.0, -0.0, -PI), (0.0, 0.0, 0.0),
              (-0.0, 0.0, -0.0), (0.0, -1.0, PI), (-0.0, -1.0, -PI),
              (0.0, 1.0, 0.0), (-0.0, 1.0, -0.0), (-1.0, 0.0, -PI / 2),
              (1.0, -0.0, PI / 2), (1.0, -INF, PI), (-1.0, -INF, -PI),
              (1.0, INF, 0.0), (-1.0, INF, -0.0), (INF, 1.0, PI / 2),
              (-INF, 1.0, -PI / 2), (INF, -INF, 3 * PI / 4),
              (-INF, -INF, -3 * PI / 4), (INF, INF, PI / 4),
              (-INF, INF, -PI / 4), (NAN, 1.0, NAN), (1.0, NAN, NAN)],
    "pow": [(0.0, -3.0, INF), (-0.0, -3.0, -INF), (0.0, -2.0, INF),
            (-0.0, -2.5, INF), (-0.0, -INF, INF), (0.0, 3.0, 0.0),
            (-0.0, 3.0, -0.0), (-0.0, 2.0, 0.0), (-0.0, 0.5, 0.0),
            (-1.0, INF, 1.0), (-1.0, -INF, 1.0), (1.0, NAN, 1.0),
            (1.0, INF, 1.0), (NAN, 0.0, 1.0), (NAN, -0.0, 1.0),
            (-8.0, 1.5, NAN), (0.5, -INF, INF), (2.0, -INF, 0.0),
            (0.5, INF, 0.0), (2.0, INF, INF), (-INF, -3.0, -0.0),
            (-INF, -2.0, 0.0), (-INF, 3.0, -INF), (-INF, 2.0, INF),
            (-INF, 0.5, INF), (INF, -1.0, 0.0), (INF, 1.0, INF),
            (NAN, 1.0, NAN), (2.0, NAN, NAN), (-8.0, 3.0, -512.0),
            (-2.0, -2.0, 0.25)],
    "fmod": [(0.0, 1.0, 0.0), (-0.0, 1.0, -0.0), (INF, 1.0, NAN),
             (1.0, 0.0, NAN), (1.0, INF, 1.0), (-7.0, 7.0, -0.0),
             (-7.5, 2.0, -1.5), (7.5, -2.0, 1.5), (NAN, 1.0, NAN),
             (1.0, NAN, NAN)],
    "ldexp": [(0.0, 5, 0.0), (-0.0, 5, -0.0), (INF, -5, INF),
              (-INF, 5, -INF), (NAN, 1, NAN), (1.5, 0, 1.5), (1.0, -1, 0.5)],
}


def annex_f():
    """The rows, and the bits each must give."""
    rows, want = [], []
    for i, o in enumerate(OPS):
        for *args, out in ANNEX_F[o.true]:
            a = bits(o.width, args[0])
            b = 0 if len(args) == 1 else args[1] & 0xFFFFFFFF \
                if o.fn == "ldexp" else bits(o.width, args[1])
            rows.append((i, a, b))
            if o.width == 32:
                out = struct.unpack("<f", struct.pack("<f", out))[0]
            want.append(bits(o.width, out))
    return rows, want


def describe(row, got):
    op, a, b = row
    return f"{OPS[op].name}({a:x}, {b:x}) = {got:x}"


# ── random arguments ────────────────────────────────────────────────────

class Tally:
    def __init__(self):
        self.worst = {}             # name -> (ulps, row, got)
        self.done = 0
        self.wrong = []             # past its bound, or not glibc's kind

    def take(self, rows, got, ref):
        for k, row in enumerate(rows):
            o = OPS[row[0]]
            hi, lo = double(ref[4 * k]), double(ref[4 * k + 1])
            cr = ref[4 * k + 2]
            if o.true in EXACT:
                e = 0.0 if got[k] == cr else math.inf
            else:
                e = ulps(o.width, got[k], hi, lo, cr)
            if e >= self.worst.get(o.name, (-1,))[0]:
                self.worst[o.name] = (e, row, got[k])
            if e > o.bound:
                self.wrong.append(f"{describe(row, got[k])}: {e:.3g} ulp")
        self.done += len(rows)


def kind(width, n):
    x = value(width, n)
    if x != x:
        return "nan"
    if math.isinf(x) or x == 0:
        return n
    return "finite"


def sweep(hew, ref, count, seed, tally):
    r = random.Random(seed)
    rows = [(i, *arguments(r, o)) for i, o in enumerate(OPS)
            for _ in range(count)]
    tally.take(rows, compiled(hew, rows), run(ref, rows, 4))


def special(hew, ref):
    """Every pair of special values: close enough, and of the sort glibc gives."""
    rows = edges()
    got, truth = compiled(hew, rows), run(ref, rows, 4)
    tally = Tally()
    tally.take(rows, got, truth)
    wrong = list(tally.wrong)
    for k, row in enumerate(rows):
        o = OPS[row[0]]
        libc = truth[4 * k + 3]
        if kind(o.width, got[k]) != kind(o.width, libc):
            wrong.append(f"{describe(row, got[k])}: glibc {libc:x}")
    return wrong, len(rows)


# ── the hard cases ──────────────────────────────────────────────────────

def table():
    """(row, the bits wanted, hi, lo) for each line."""
    out = []
    with open(TABLE, encoding="utf-8") as f:
        for line in f:
            if line.startswith("#"):
                continue
            name, a, b, want, hi, lo = line.split()
            out.append(((BY_NAME[name], int(a, 16), int(b, 16)), int(want, 16),
                        double(int(hi, 16)), double(int(lo, 16))))
    return out


def true_value(mp, o, a, b):
    """At 2000 bits: enough to take 2^1024 from a multiple of pi/2."""
    x = mp.mpf(value(64, a))
    y = mp.mpf(value(64, b))
    f = {"sin": mp.sin, "cos": mp.cos, "tan": mp.tan, "asin": mp.asin,
         "acos": mp.acos, "atan": mp.atan, "exp": mp.exp, "log": mp.log,
         "atan2": mp.atan2, "pow": mp.power}[o.true]
    return f(x, y) if o.arity == 2 else f(x)


def near_multiples(mp):
    """f64s that come very close to a multiple of pi/2: for each exponent the
       last convergent of the continued fraction of 2^e * 2/pi whose
       denominator is a significand."""
    found = []
    for e in range(-52, 972):
        alpha = mp.mpf(2) ** e * 2 / mp.pi
        frac = alpha - mp.floor(alpha)
        q0, q1 = 0, 1
        while frac:
            inv = 1 / frac
            a = int(mp.floor(inv))
            frac = inv - a
            q0, q1 = q1, a * q1 + q0
            if q1 >= 2 ** 53:
                break
        m = q0
        if not m:
            continue
        while m < 2 ** 52:
            m *= 2
        if m >= 2 ** 53:
            continue
        t = m * alpha
        found.append((abs(t - mp.nint(t)), math.ldexp(m, e)))
    found.sort()
    return [x for _, x in found[:24]] + [x for _, x in found[24::60]]


def make_table():
    from mpmath import mp
    mp.prec = 2000
    with tempfile.TemporaryDirectory() as d:
        _, hew, ref = build(d)
        # The worst found among random arguments, by function.
        r = random.Random("table")
        worst = []
        for i, o in enumerate(OPS):
            if o.width != 64 or o.true in EXACT or o.part:
                continue
            rows = [(i, *arguments(r, o)) for _ in range(400_000)]
            got, truth = compiled(hew, rows), run(ref, rows, 4)
            errs = sorted(((ulps(64, got[k], double(truth[4 * k]),
                                 double(truth[4 * k + 1]), truth[4 * k + 2]), k)
                           for k in range(len(rows))), reverse=True)
            worst += [rows[k] for _, k in errs[:30]]
        rows = list(worst)
        for x in near_multiples(mp):
            rows += [(BY_NAME[f"{f}64"], bits64(x), 0)
                     for f in ("sin", "cos", "tan")]
        named = {
            "exp": [709.782712893384, -745.1332191019411, -708.3964185322641,
                    -708.3964185322642, -740.0, 1e-9, -1e-9, 0.34657359027997264,
                    1.0, -1.0, 100.0],
            "log": [1.0000000000000002, 0.9999999999999999, 1.4142135623730951,
                    1.4142135623730954, 5e-324, 2.2250738585072009e-308,
                    1.7976931348623157e308, 10.0, 0.5],
            "atan": [0.35, 0.35000000000000003, 0.75, 0.7500000000000001, 1.0,
                     1.0000000000000002, 1e18, 1e-7],
            "asin": [0.9999999999999999, 0.5, 0.7071067811865475,
                     0.7071067811865476, 1e-8, -0.9999999999],
            "acos": [0.9999999999999999, -0.9999999999999999, 0.5,
                     0.7071067811865476, 1e-18, 1e-17],
        }
        for f, xs in named.items():
            rows += [(BY_NAME[f"{f}64"], bits64(x), 0) for x in xs]
        pairs = [(1.0000000000000002, 3.0e18), (0.9999999999999999, -6.0e18),
                 (2.0, 1023.9999999999999), (2.0, -1074.0), (2.0, -1073.5),
                 (10.0, 308.0), (10.0, -323.0), (1.5, 1750.0), (3.0, 33.0),
                 (7.0, 0.5), (5e-324, -0.5), (1.7976931348623157e308, 0.9999),
                 (0.7071067811865476, 2000.0), (-3.0, -677.0), (1e-300, -1.02)]
        rows += [(BY_NAME["pow64"], bits64(x), bits64(y)) for x, y in pairs]
        pairs = [(5e-324, -1.0), (-5e-324, -1.7976931348623157e308),
                 (1e-300, 1e300), (1e308, 1e308), (-1e-310, 3e-310),
                 (1.0, 3.0), (3.0, -1.0), (0.35, 1.0), (0.75, 1.0)]
        rows += [(BY_NAME["atan2_64"], bits64(x), bits64(y)) for x, y in pairs]
        rows = list(dict.fromkeys(rows))
        got = compiled(hew, rows)
    lines = ["# Made by `python3 tests/elementary.py --table`, with mpmath.",
             "# name, arguments, the bits hew must give, the true value as two"
             " f64s."]
    for row, g in zip(rows, got):
        o = OPS[row[0]]
        t = true_value(mp, o, row[1], row[2])
        if abs(t) < SMALL:
            t = mp.ldexp(t, SCALE)
        hi = float(t)
        lo = float(t - mp.mpf(hi)) if math.isfinite(hi) else 0.0
        lines.append(f"{o.name} {row[1]:x} {row[2]:x} {g:x} "
                     f"{bits64(hi):x} {bits64(lo):x}")
    with open(TABLE, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{len(rows)} cases")


# ── every f32 ───────────────────────────────────────────────────────────

SWEPT = ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "floor",
         "ceil", "trunc", "abs", "sincos.sin", "sincos.cos"]
THREADS = 8


def exhaustive_c(folder):
    """hew's C, and C beside it that calls it for all 2^32 arguments, against
       glibc's long double: 11 bits more than an f64, so 40 more than wanted.
       Where that cannot tell which way to round, libquadmath is asked."""
    calls = ", ".join(f"{f}32" for f in SWEPT if "." not in f)
    path = os.path.join(folder, "every.hew")
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"use float {{ {calls}, sincos32 }}\n")
        f.write("fn main() -> u8 uses { } {\n")
        for i, name in enumerate(x for x in SWEPT if "." not in x):
            f.write(f"    let a{i} = {name}32(0.0f);\n")
        f.write("    let s = sincos32(0.0f);\n    0\n}\n")
    gen = hewc.compile_c(path, "main", every=True)
    gen = re.sub(r"^int main\(", "int hew_main(", gen, flags=re.M)

    def made(name):
        return re.search(rf"\b(f\d+_{name})\(float ", gen).group(1)
    tests = ""
    for i, f in enumerate(SWEPT):
        base, _, part = f.partition(".")
        call = f"{made(base + '32')}(x)" + (f".m_{part}" if part else "")
        true = {"abs": "fabs"}.get(part or base, part or base)
        tests += f"static void run{i}(uint32_t from, uint32_t to, Sum *s) " \
                 f"{{ EVERY({call}, {true}l, {true}q) }}\n"
    runs = ", ".join(f"run{i}" for i in range(len(SWEPT)))
    names = ", ".join(f'"{f}"' for f in SWEPT)
    src = gen + """
#include <math.h>
#include <quadmath.h>
#include <pthread.h>
typedef struct { double worst; uint32_t at; uint64_t off, bits; } Sum;
static uint32_t bits_of(float x) { uint32_t n; memcpy(&n, &x, 4); return n; }
/* The error in units in the last place of an f32 of the true value's binade. */
static double err(float got, long double t) {
    int e; long double m = frexpl(fabsl(t), &e);
    (void)m; e -= 1; if (e < -126) e = -126;
    return (double)fabsl(((long double)got - t) / ldexpl(1, e - 23)); }
#define EVERY(CALL, L, Q) \\
    uint32_t n = from; do { \\
        float x; memcpy(&x, &n, 4); \\
        float got = CALL; long double t = L((long double)x); \\
        float want = (float)t; \\
        if (t != t || want != want) { \\
            if (bits_of(got) != 0x7fc00000u) { s->bits++; s->at = n; \\
                s->worst = 1.0 / 0; } } \\
        else { \\
            /* too near halfway for a long double to say */ \\
            if (t != want && (float)(t * (1 + 0x1p-60L)) != (float)(t * (1 - 0x1p-60L))) \\
                want = (float)Q((__float128)x); \\
            if (bits_of(got) != bits_of(want)) { \\
                s->off++; \\
                double e = isinf(want) || isinf(got) || want == 0 \\
                    ? 1.0 / 0 : err(got, t); \\
                if (e > s->worst) { s->worst = e; s->at = n; } } \\
            else if (t != 0 && !isinf(want)) { double e = err(got, t); \\
                if (e > s->worst) { s->worst = e; s->at = n; } } } \\
    } while (n++ != to);
""" + tests + f"""
static void (*const runs[])(uint32_t, uint32_t, Sum *) = {{ {runs} }};
static const char *const names[] = {{ {names} }};
""" + """
typedef struct { int which; uint32_t from, to; Sum sum; } Part;
static _Atomic uint32_t next_chunk;
static Part parts[4096];
static void *worker(void *a) { (void)a;
    for (uint32_t i; (i = atomic_fetch_add(&next_chunk, 1)) < 4096;)
        runs[parts[i].which](parts[i].from, parts[i].to, &parts[i].sum);
    return 0; }
int main(int argc, char **argv) {
    hew_deadline();
    for (int f = 0; f < (int)(sizeof runs / sizeof *runs); f++) {
        int wanted = argc == 1;
        for (int i = 1; i < argc; i++) wanted |= !strcmp(argv[i], names[f]);
        if (!wanted) continue;
        for (uint32_t i = 0; i < 4096; i++)
            parts[i] = (Part){ f, i << 20, (i << 20) + 0xfffff, { 0, 0, 0, 0 } };
        next_chunk = 0;
        pthread_t t[THREADS];
        for (int i = 0; i < THREADS; i++) pthread_create(&t[i], 0, worker, 0);
        for (int i = 0; i < THREADS; i++) pthread_join(t[i], 0);
        Sum s = { 0, 0, 0, 0 };
        for (int i = 0; i < 4096; i++) {
            Sum *p = &parts[i].sum;
            if (p->worst > s.worst) { s.worst = p->worst; s.at = p->at; }
            s.off += p->off; s.bits += p->bits; }
        printf("%s32: worst %.6f ulp at %08x, %llu not correctly rounded, "
               "%llu NaNs not the one NaN\\n", names[f], s.worst, s.at,
               (unsigned long long)s.off, (unsigned long long)s.bits);
        fflush(stdout);
    }
    return 0; }
"""
    out = os.path.join(folder, "every")
    subprocess.run(hewc.CC + [f"-DTHREADS={THREADS}", "-w", "-pthread", "-x",
                              "c", "-", "-o", out, "-lquadmath", "-lm"],
                   input=src, text=True, check=True)
    return out


def exhaustive(names):
    with tempfile.TemporaryDirectory() as d:
        exe = exhaustive_c(d)
        return subprocess.run([exe, *names]).returncode


# ── the suite ───────────────────────────────────────────────────────────

def check(case, n=2_000, seed="suite"):
    """All of it but the 2^32, for the suite. `n` arguments a function."""
    with tempfile.TemporaryDirectory() as d:
        path, hew, ref = build(d)

        rows, want = annex_f()
        got = compiled(hew, rows)
        bad = [f"{describe(r, g)}, wanted {w:x}"
               for r, g, w in zip(rows, got, want) if g != w]
        case(f"elementary: {len(rows)} special cases are as Annex F says",
             not bad, f"{len(bad)}: " + "; ".join(bad[:3]))

        bad, did = special(hew, ref)
        case(f"elementary: {did} pairs of special values", not bad,
             f"{len(bad)}: " + "; ".join(bad[:3]))

        hard = table()
        rows = [h[0] for h in hard]
        got = compiled(hew, rows)
        bad = [f"{describe(r, g)}, wanted {w:x}"
               for (r, w, _, _), g in zip(hard, got) if g != w]
        case(f"elementary: {len(hard)} hard cases give the bits saved", not bad,
             f"{len(bad)}: " + "; ".join(bad[:3]))
        worst = {}
        for (row, w, hi, lo), g in zip(hard, got):
            o = OPS[row[0]]
            # A tiny answer says that hi and lo are scaled.
            e = ulps(64, g, hi, lo, g if abs(double(g)) < SMALL else bits64(hi))
            worst[o.name] = max(e, worst.get(o.name, 0))
        bad = [f"{k} {v:.3f}" for k, v in worst.items()
               if v > OPS[BY_NAME[k]].bound]
        case("elementary: and each is within its bound", not bad, str(bad))

        tally = Tally()
        sweep(hew, ref, n, seed, tally)
        case(f"elementary: {tally.done} random arguments, each within its bound",
             not tally.wrong,
             f"{len(tally.wrong)}: " + "; ".join(tally.wrong[:3]))

        # Interpreted: a share of all of the above.
        r = random.Random(seed)
        rows = [(i, *arguments(r, o)) for i, o in enumerate(OPS)
                for _ in range(max(8, n // 100))]
        rows += r.sample(edges(), 600) + [h[0] for h in hard[::6]]
        rows += annex_f()[0][::3]
        got = compiled(hew, rows)
        decls, checker = program(path)
        it = Interp(decls, path)
        bad = []
        for row, g in zip(rows, got):
            i = it.call("answer", list(row))
            if i != g:
                bad.append(f"{describe(row, g)}, interpreted {i:x}")
        case(f"elementary: {len(rows)} interpreted and compiled, to the bit",
             not bad, f"{len(bad)}: " + "; ".join(bad[:3]))


def main(argv):
    if argv[1:2] == ["--all"]:
        return exhaustive(argv[2:])
    if argv[1:2] == ["--table"]:
        make_table()
        return 0
    millions = float(argv[1]) if len(argv) > 1 else 0.3
    seed = argv[2] if len(argv) > 2 else "1"
    failed = []

    def case(name, ok, why=""):
        print(("  ok  " if ok else "FAIL  ") + name + ("" if ok else f": {why}"))
        if not ok:
            failed.append(name)
    check(case, 2_000, seed)
    with tempfile.TemporaryDirectory() as d:
        _, hew, ref = build(d)
        tally = Tally()
        i = 0
        while tally.done < millions * 1e6:
            sweep(hew, ref, 4_000, f"{seed}:{i}", tally)
            i += 1
            print(f"\r{tally.done / 1e6:.1f} of {millions:g} million", end="",
                  flush=True)
    print()
    for name, (e, row, got) in sorted(tally.worst.items()):
        print(f"  {name:14} {e:8.4f} ulp  at {describe(row, got)}")
    print(f"{len(tally.wrong)} past their bound")
    for x in tally.wrong[:20]:
        print(" ", x)
    return 1 if failed or tally.wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
