#!/usr/bin/env python3
"""The constants of std/float.hew, from mathematics alone. Needs mpmath.

    python3 tools/coefficients.py

Each polynomial is the one through the Chebyshev points of its interval, which
is within a whisker of the best, rounded to f64. The figure beside it is how far
the rounded one strays from the function, relative to what it is a part of.
"""
import struct

from mpmath import atan, chebyfit, cos, exp, floor, ln, mp, mpf, nint, pi, sin, sqrt

mp.prec = 400


def show(x):
    return "%.17g" % float(x)


def series(x, first, ratio, start=0):
    """Sum of first * ratio(n) ... until it no longer matters."""
    total, term, n = mpf(0), first, start
    while abs(term) > mpf(2) ** -390:
        total += term
        term = ratio(term, n)
        n += 1
    return total


# Each is a function of z = r*r (or of r), written as its series so that there
# is nothing to cancel at 0.
def sine(z):        # (sin r / r - 1) / z
    return series(z, mpf(-1) / 6,
                  lambda t, n: -t * z / ((2 * n + 4) * (2 * n + 5)))


def cosine(z):      # (cos r - 1 + z/2) / z^2
    return series(z, mpf(1) / 24,
                  lambda t, n: -t * z / ((2 * n + 5) * (2 * n + 6)))


def arctan(z):      # (atan t / t - 1) / z
    return series(z, mpf(-1) / 3,
                  lambda t, n: -t * z * (2 * n + 3) / (2 * n + 5))


def expo(r):        # (e^r - 1 - r) / r^2
    return series(r, mpf(1) / 2, lambda t, n: t * r / (n + 3))


def odd_tail(k):    # (atanh(s)*2/s - its first k terms) / z^k
    def f(z):
        return sum((2 * z ** (n - k) / (2 * n + 1) for n in range(k, k + 90)),
                   mpf(0))
    return f


def fit(name, f, a, b, n, weight):
    cs = [mpf(float(c)) for c in chebyfit(f, [a, b], n)]        # high first
    worst = 0
    for i in range(400):
        z = a + (b - a) * mpf(i) / 399
        p = 0
        for c in cs:
            p = p * z + c
        worst = max(worst, abs((p - f(z)) * weight(z)))
    print(f"{name}: {n} terms, 2^{float(mp.log(worst, 2)):.1f}")
    for i, c in enumerate(reversed(cs)):
        print(f"    c{i} = {show(c)}")


def split(name, x, bits, parts):
    """x as `parts` f64s, all but the last of `bits` significant bits."""
    out = []
    for i in range(parts):
        if i == parts - 1:
            y = mpf(float(x))
        else:
            e = int(floor(mp.log(abs(x), 2)))
            unit = mpf(2) ** (e - bits + 1)
            y = nint(x / unit) * unit
        out.append(y)
        x -= y
    print(name, " ".join(show(y) for y in out))


def main():
    quarter = (pi / 4 * mpf("1.01")) ** 2
    for n, what in ((7, "64"), (5, "32")):
        fit("sine " + what, sine, mpf(0), quarter, n, lambda z: z)
    for n, what in ((7, "64"), (5, "32")):
        fit("cosine " + what, cosine, mpf(0), quarter, n, lambda z: z * z * sqrt(2))
    atop = mpf("0.3501") ** 2
    for n, what in ((13, "64"), (9, "32")):
        fit("arctan " + what, arctan, mpf(0), atop, n, lambda z: z)
    half = mpf("0.3470")
    for n, what in ((11, "64"), (8, "32")):
        fit("exp " + what, expo, -half, half, n, lambda r: r * r * sqrt(2))
    smax = ((sqrt(2) - 1) / (sqrt(2) + 1)) ** 2 * mpf("1.001")
    for n, what in ((8, "64"), (5, "32")):
        fit("log " + what, odd_tail(1), mpf(0), smax, n, lambda z: z / 2)
    fit("log for pow", odd_tail(3), mpf(0), smax, 10, lambda z: z ** 3 / 2)
    split("pi/2 in 33 bits:", pi / 2, 33, 4)
    split("pi/2:", pi / 2, 53, 2)
    print("pi/2 less its first 33 bits:", show(pi / 2 - mpf(1.5707963267341256)))
    split("pi:", pi, 53, 2)
    split("atan 1/2:", atan(mpf(1) / 2), 53, 2)
    split("pi/4:", pi / 4, 53, 2)
    split("ln 2 in 42 bits:", ln(2), 42, 2)
    split("ln 2 in 42 bits, three:", ln(2), 42, 3)
    split("ln 2:", ln(2), 53, 2)
    split("2/3:", mpf(2) / 3, 53, 2)
    split("2/5:", mpf(2) / 5, 53, 2)
    print("2/pi", show(2 / pi), " 1/ln 2", show(1 / ln(2)))
    # Two words of nothing go first, so that a shift may start before the point.
    with mp.workprec(1400):
        bits = int(floor(2 / pi * mpf(2) ** (32 * 38)))
    print("2/pi, 32 bits at a time:")
    print([0, 0] + [bits >> 32 * (37 - i) & 0xFFFFFFFF for i in range(38)])


if __name__ == "__main__":
    main()
