"""hew — floats, as the interpreter has them.

IEEE 754, to nearest, ties to even: `f32` is binary32 and `f64` is binary64,
and each operation rounds once, to its own width. Compiled code must give the
same bits, and `tests/floats.py` asks whether it does.

Python has only binary64. Working one operation out in that and then rounding
it to binary32 is the same as rounding once, for + - * / and the square root,
because 53 bits are more than twice 24 and two. It is NOT so of a number read
from text or from an integer, so those are rounded once, from the exact value.

A value is an `F32` or an `F64` and nothing else, so what an operation is done
in is never in doubt. Every NaN is one NaN: only `to_bits` could tell two
apart, and it does not.
"""
from __future__ import annotations
import ctypes
import math
import struct
from fractions import Fraction

NAN32, NAN64 = 0x7FC00000, 0x7FF8000000000000


class F64(float):
    __slots__ = ()
    width = 64

    def __repr__(self):
        return "nan" if self != self else "%.17g" % self


class F32(float):
    """Always a value binary32 has."""
    __slots__ = ()
    width = 32

    def __repr__(self):
        return "nan" if self != self else "%.9g" % self


def f32(x):
    """Binary64 to binary32, rounded once."""
    return F32(ctypes.c_float(x).value)


KINDS = {"f32": (F32, 24, -149, 127), "f64": (F64, 53, -1074, 1023)}


def nearest(q, name):
    """The value nearest an exact one, or None if that is past the largest."""
    kind, bits, least, most = KINDS[name]
    if q == 0:
        return kind(0.0)
    a = abs(q)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fraction(2) ** e > a:
        e -= 1                              # now 2 ** e <= a < 2 ** (e + 1)
    unit = max(e - bits + 1, least)
    n = round(a / Fraction(2) ** unit)      # ties go to even
    if n * Fraction(2) ** unit >= Fraction(2) ** (most + 1):
        return None
    x = math.ldexp(n, unit)
    return kind(-x if q < 0 else x)


def literal(text):
    """What a decimal literal says, in the width its ending gives it."""
    name = "f32" if text.endswith("f") else "f64"
    return nearest(Fraction(text.rstrip("f").replace("_", "")), name)


def arith(op, a, b):
    kind = f32 if a.width == 32 else F64
    x, y = float(a), float(b)
    if op == "+":
        return kind(x + y)
    if op == "-":
        return kind(x - y)
    if op == "*":
        return kind(x * y)
    if y != 0:
        return kind(x / y)
    if x == 0 or x != x:
        return kind(math.nan)
    return kind(math.copysign(math.inf, x) * math.copysign(1.0, y))


def negate(a):
    return type(a)(-float(a))


def sqrt(a):
    kind = f32 if a.width == 32 else F64
    return kind(math.nan if a < 0 else math.sqrt(a))


def convert(x, name):
    """To a float, from the other width or from an integer."""
    if isinstance(x, float):
        return f32(x) if name == "f32" else F64(x)
    return nearest(Fraction(x), name)


def to_integer(x, width, signed):
    """Towards zero, held to the ends of the range. NaN is 0."""
    lo = -(1 << width - 1) if signed else 0
    hi = (1 << width - signed) - 1
    if x != x:
        return 0
    if x in (math.inf, -math.inf):
        return hi if x > 0 else lo
    return min(max(int(x), lo), hi)


def to_bits(x):
    if x.width == 32:
        return NAN32 if x != x else \
            struct.unpack("<I", struct.pack("<f", x))[0]
    return NAN64 if x != x else struct.unpack("<Q", struct.pack("<d", x))[0]


def f32_from_bits(n):
    return F32(struct.unpack("<f", struct.pack("<I", n))[0])


def f64_from_bits(n):
    return F64(struct.unpack("<d", struct.pack("<Q", n))[0])
