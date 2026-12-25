#!/usr/bin/env python3
"""The inputs for CHANGE.md: every one of the old ones, whose answers have a
field more, and new ones. `changed-day` is the one that is timed.

    python3 cases.py DIR [NAME ...]
"""
import importlib.util
import os
import random
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location(
    "old", os.path.join(os.path.dirname(HERE), "cases.py"))
old = importlib.util.module_from_spec(_s)
_s.loader.exec_module(old)
head, new, cancel, amend, M32 = old.head, old.new, old.cancel, old.amend, old.M32


def kill(side, id, price, qty):
    return struct.pack("<BBQII", 4, side, id, price, qty)


def ice(side, id, price, qty, show):
    return struct.pack("<BBQIII", 5, side, id, price, qty, show)


def mixed(seed, n, limit, ids, lo, hi, most, odd=0.02):
    r = random.Random(seed)
    yield head(limit)
    for _ in range(n):
        id = r.randrange(ids)
        price = r.randint(lo, hi) if r.random() > odd else r.choice((0, M32))
        qty = r.randint(1, most) if r.random() > odd else 0
        side = r.randrange(2) if r.random() > odd else r.randint(2, 255)
        k = r.random()
        if k < 0.25:
            yield new(side, id, price, qty)
        elif k < 0.40:
            yield kill(side, id, price, qty * r.randint(1, 3) & M32)
        elif k < 0.60:
            show = r.choice((r.randint(1, most), max(1, qty // 7),
                             qty // 1000, qty // 1000 + 1))
            yield ice(side, id, price, qty, show)
        elif k < 0.75:
            yield cancel(id)
        else:
            yield amend(id, price, qty)


def day(n, seed):
    """The old day, with one new order in ten a fill or kill at a better
       price, and one in ten an iceberg."""
    r = random.Random(seed + 1000)
    for m in old.day(n, seed):
        if m[0] == 1 and len(m) == 18:
            _, side, id, price, qty = struct.unpack("<BBQII", m)
            k = r.random()
            if k < 0.1:
                m = kill(side, id, max(1, price + (30 if side == 0 else -30)),
                         qty)
            elif k < 0.2:
                m = ice(side, id, price, qty * 5, qty)
        yield m


def kills(n, tries):
    """Many orders at one price, and orders that ask for one more than there
       is: to add them up each time is too slow."""
    yield head(M32)
    for i in range(n):
        yield new(1, i, 50, 3) if i % 2 else ice(1, i, 50, 9, 2)
    for i in range(tries):
        yield kill(0, n + i, 50, 6 * n + 1)
    yield kill(0, n, 50, 6 * n)


def slices(n):
    """Icebergs in one queue, each as thin as is allowed, all taken."""
    yield head(M32)
    for i in range(n):
        yield ice(0, i, 9, 1000, 1)
    yield new(1, n, 9, 1000 * n - 7)


def ice_moves(n):
    """Icebergs amended and cancelled in the middle of a long queue."""
    r = random.Random(8)
    yield head(M32)
    for i in range(n):
        yield ice(1, i, 9, 100, 10)
    order = list(range(n))
    r.shuffle(order)
    for i in order[:n // 2]:
        yield amend(i, 9, 1 + i % 100)
    for i in order[n // 4:n // 2]:
        yield cancel(i)
    yield new(0, n, 9, 20 * n)


THIN = [M32 // 1000 - 1, M32 // 1000, M32 // 1000 + 1, M32 // 1000 + 2,
        2 * (M32 // 1000) + 2, 2 ** 31, M32]
CASES = dict(old.CASES)
del CASES["day"]
CASES |= {
    "changed-day": lambda: day(5000000, 1),
    "changed-small-day": lambda: day(200000, 2),
    "changed-kill": lambda: [
        head(2), new(1, 1, 10, 5), new(1, 2, 11, 5), kill(0, 3, 10, 6),
        kill(0, 3, 11, 11), kill(0, 1, 11, 1), kill(0, 3, 11, 6),
        kill(0, 4, 12, 4), kill(0, 4, 12, 1), kill(1, 4, 1, 1),
        kill(2, 4, 0, 0), kill(0, 4, 0, 1), kill(0, 4, 1, 0)],
    "changed-kill-ice": lambda: [
        head(9), ice(1, 1, 10, 20, 3), new(1, 2, 10, 4), kill(0, 3, 10, 25),
        kill(0, 3, 10, 24)],
    "changed-queue": lambda: [
        head(9), ice(1, 1, 10, 10, 3), new(1, 2, 10, 4), ice(1, 3, 10, 5, 2),
        new(0, 4, 10, 3), new(0, 5, 10, 5), new(0, 6, 10, 2),
        new(1, 7, 10, 1), new(0, 8, 10, 7)],
    "changed-ice-trades": lambda: [
        head(3), new(1, 1, 10, 5), ice(0, 2, 10, 12, 3), ice(0, 3, 9, 2, 50),
        ice(0, 4, 9, 2, 1), ice(0, 5, 9, 2, 1), new(1, 6, 9, 8)],
    "changed-ice-checks": lambda: [
        head(1), ice(2, 1, 0, 0, 0), ice(0, 1, 5, 5, 0), ice(0, 1, 0, 5, 5),
        ice(0, 1, 5, 1001, 1), ice(0, 1, 5, 1000, 1), ice(0, 1, 5, 1001, 1),
        ice(0, 1, 5, 9, 9), ice(0, 2, 5, 9, 9)],
    "changed-amend-ice": lambda: [
        head(9), ice(1, 1, 10, 10, 4), new(1, 2, 10, 9), new(0, 3, 10, 1),
        amend(1, 10, 9), amend(1, 10, 5), amend(1, 10, 2), amend(1, 10, 3),
        amend(1, 10, 4001), amend(1, 10, 4000), new(0, 4, 10, 15),
        amend(1, 0, 4001), amend(7, 5, 4001), amend(1, 12, 4001),
        amend(1, 12, 9), amend(2, 12, 4000000)],
    "changed-thin": lambda: [head(M32)] + [
        ice(0, i * 10 + j, 5, q, s) for i, s in enumerate(THIN)
        for j, q in enumerate((M32, M32 - 295, M32 - 296, 1000, 1))] + [
        amend(i * 10 + 4, 5, q) for i in range(len(THIN))
        for q in (M32, 1001, 2 ** 31)],
    "changed-largest": lambda: [
        head(M32), ice(1, 1, M32, M32, M32), ice(1, 2, M32, M32, 2 ** 31),
        ice(1, 3, M32, M32, M32 // 1000 + 1), kill(0, 9, M32, M32),
        kill(0, 9, M32 - 1, M32), new(0, 9, M32, M32), kill(0, 10, M32, M32),
        kill(0, 10, M32, 1)],
    "hard-kills": lambda: kills(500000, 500000),
    "hard-slices": lambda: slices(3000),
    "hard-ice-moves": lambda: ice_moves(400000),
}
for s in range(12):
    CASES[f"changed-mixed-{s}"] = lambda s=s: mixed(
        s, 20000, (5, 30, 300, M32)[s % 4], (12, 60, 2000)[s % 3],
        100, (103, 120, 400)[s // 4], (3, 5000, M32)[s % 3])
for i, m in enumerate([kill(0, 1, 5, 5), ice(0, 1, 5, 5, 5)]):
    for cut in (1, 2, 17, len(m) - 1):
        CASES[f"changed-cut-{i + 4}-{cut}"] = lambda m=m, cut=cut: [
            head(9), new(1, 1, 9, 9), m[:cut]]
SAMPLES = {**old.SAMPLES,
    "4": lambda: [
        head(10), ice(1, 1, 100, 10, 4), new(1, 2, 100, 5), new(1, 3, 101, 5),
        new(0, 4, 100, 11), kill(0, 5, 101, 10), kill(0, 5, 101, 6),
        ice(0, 6, 90, 5000, 4), ice(0, 6, 90, 40, 4), amend(6, 90, 30),
        kill(1, 7, 90, 9)],
    "5": lambda: mixed(99, 3000, 40, 100, 100, 110, 50),
}


if __name__ == "__main__":
    os.makedirs(sys.argv[1], exist_ok=True)
    for name in sys.argv[2:] or CASES:
        old.write(sys.argv[1], name, {**CASES, **SAMPLES}[name])
