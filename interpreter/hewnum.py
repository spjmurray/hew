"""hew — numbers, as the solver sees them.

A hew integer IS an integer. An operation gives the exact result, and the
executor owes that it fits its type; nothing wraps, so nothing here says
what wrapping means. That is the whole semantics of arithmetic, and it is
in `hewvc.py`, once.

What is here is how a number is written down for the solver. Two ways,
because no one theory does both jobs: integers reason about sums and
products, and bits about masks. They have the same interface and must
never disagree; the tests hold them to it. A declaration is rendered in
integers unless it works on bits, in which case all of it is.
"""
from __future__ import annotations


class NeedsBits(Exception):
    """This declaration works on bits, so it must be rendered in them."""


def limits(w, signed):
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed \
        else (0, (1 << w) - 1)


class Integers:
    """A number is an unbounded integer. Its type is a fact about it."""

    def __init__(self, z3, ctx):
        self.z3, self.ctx = z3, ctx

    def sort(self, w, signed):
        return self.z3.IntSort(self.ctx)

    def const(self, n):
        return self.z3.IntVal(n, self.ctx)

    def load(self, term, w, signed):
        return term

    store = load

    def in_type(self, term, w, signed):
        return self.within(term, *limits(w, signed))

    def within(self, x, lo, hi):
        return self.z3.And(x >= lo, x <= hi)

    def compare(self, op, x, y):
        return op(x, y)

    def exact(self, op, x, y):
        z3 = self.z3
        if op in ("/", "%"):
            # Towards zero. The solver's own remainder is never negative.
            def f(a):
                return a / y if op == "/" else a % y
            return z3.If(x >= 0, f(x), -f(-x))
        try:
            return {"+": lambda: x + y, "-": lambda: x - y,
                    "*": lambda: x * y}[op]()
        except KeyError:
            raise NeedsBits(op)

    def shift(self, op, x, by):
        raise NeedsBits(op)

    def popcount(self, term):
        raise NeedsBits("popcount")


class Bits:
    """A number is a signed bitvector wide enough to hold it exactly.
       Storing one cuts it to its type's width, which loses nothing once
       it is known to fit."""

    def __init__(self, z3, ctx):
        self.z3, self.ctx = z3, ctx

    def sort(self, w, signed):
        return self.z3.BitVecSort(w, self.ctx)

    def const(self, n):
        return self.z3.BitVecVal(n, n.bit_length() + 1, self.ctx)

    def load(self, term, w, signed):
        return term if signed else self.z3.ZeroExt(1, term)

    def store(self, x, w, signed):
        return self.z3.Extract(w - 1, 0, x) if x.size() >= w \
            else self.z3.SignExt(w - x.size(), x)

    def in_type(self, term, w, signed):
        return None                     # its width already says so

    def wide(self, w, *xs):
        return [self.z3.SignExt(w - x.size(), x) if x.size() < w else x
                for x in xs]

    def within(self, x, lo, hi):
        lo, hi = self.const(lo), self.const(hi)
        x, lo, hi = self.wide(max(x.size(), lo.size(), hi.size()), x, lo, hi)
        return self.z3.And(x >= lo, x <= hi)

    def compare(self, op, x, y):
        return op(*self.wide(max(x.size(), y.size()), x, y))

    def exact(self, op, x, y):
        z3 = self.z3
        x, y = self.wide(x.size() + y.size() if op == "*"
                         else max(x.size(), y.size()) + 1, x, y)
        return {"+": lambda: x + y, "-": lambda: x - y, "*": lambda: x * y,
                "/": lambda: x / y, "%": lambda: z3.SRem(x, y),
                "&": lambda: x & y, "|": lambda: x | y,
                "^": lambda: x ^ y}[op]()

    def shift(self, op, x, by):
        """On a u32, and total: past the end there is nothing left."""
        z3 = self.z3
        x = self.store(x, 32, False)
        gone = z3.Not(self.within(by, 0, 31))
        by = self.store(by, 32, False)
        out = x << by if op == "shl" else z3.LShR(x, by)
        return self.load(z3.If(gone, z3.BitVecVal(0, 32, self.ctx), out), 32, False)

    def popcount(self, term):
        z3, sums = self.z3, [self.z3.ZeroExt(31, self.z3.Extract(i, i, term))
                             for i in range(term.size())]
        while len(sums) > 1:
            sums = [z3.Sum(*sums[i:i + 2]) for i in range(0, len(sums), 2)]
        return self.load(sums[0], 32, False)
