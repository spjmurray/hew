#!/usr/bin/env python3
"""The inputs that the entrants are judged on.

    python3 cases.py DIR            # every input, NAME.in
    python3 cases.py DIR NAME ...   # only these

Two families: `right-*` asks whether the answer is right on ordinary work, and
`hard-*` whether it stands up to hostile work. `day` is the one that is timed.
"""
import os
import random
import struct
import sys

M32, M64 = 2 ** 32 - 1, 2 ** 64 - 1


def head(limit):
    return struct.pack("<I", limit)


def new(side, id, price, qty):
    return struct.pack("<BBQII", 1, side, id, price, qty)


def cancel(id):
    return struct.pack("<BQ", 2, id)


def amend(id, price, qty):
    return struct.pack("<BQII", 3, id, price, qty)


def mixed(seed, n, limit, ids, lo, hi, most, odd=0.02):
    """Every kind of message over few ids and prices, so that all meet."""
    r = random.Random(seed)
    yield head(limit)
    for _ in range(n):
        id = r.randrange(ids)
        price = r.randint(lo, hi) if r.random() > odd else r.choice((0, M32))
        qty = r.randint(1, most) if r.random() > odd else 0
        k = r.random()
        if k < 0.55:
            side = r.randrange(2) if r.random() > odd else r.randint(2, 255)
            yield new(side, id, price, qty)
        elif k < 0.75:
            yield cancel(id)
        else:
            yield amend(id, price, qty)


def day(n, seed=1):
    """A day's trading: a price that wanders, most orders near it, most of
       them cancelled or amended before they trade."""
    r = random.Random(seed)
    rnd = r.random
    yield head(1000000)
    mid, live, next_id = 100000, [], 1
    for _ in range(n):
        k = rnd()
        if k < 0.5 or len(live) < 100000:
            mid = max(5000, mid + (k < 0.1) - (k > 0.4 and k < 0.5))
            side = rnd() < 0.5
            away = int(rnd() ** 3 * 2000) - 12
            price = mid + away if side else mid - away
            id = next_id * 0x9E3779B97F4A7C15 & M64
            next_id += 1
            live.append((id, price))
            yield new(side, id, price, int(rnd() * 500) + 1)
        else:
            i = int(rnd() * len(live))
            id, price = live[i]
            if k < 0.92:
                live[i] = live[-1]
                live.pop()
                yield cancel(id)
            else:
                if k < 0.96:
                    price += int(rnd() * 21) - 10
                    live[i] = id, price
                yield amend(id, price, int(rnd() * 500) + 1)


def one_price(n):
    """n orders at one price, amended and cancelled from the middle out,
       and the rest swept by one order."""
    r = random.Random(5)
    yield head(M32)
    for i in range(n):
        yield new(1, i, 700, 10)
    order = list(range(n))
    r.shuffle(order)
    for i in order[:n // 3]:
        yield cancel(i)
    for i in order[n // 3:2 * n // 3]:
        yield amend(i, 700, 5 + i % 20)
    yield new(0, n, 700, M32)


def many_prices(n):
    """n prices, put in and taken out in no order."""
    r = random.Random(6)
    yield head(M32)
    prices = r.sample(range(1, M32), n)
    for i, p in enumerate(prices):
        yield new(0 if p < 2 ** 31 else 1, i, p, 1 + i % 9)
    for i in range(0, n, 2):
        yield cancel(i)
    yield new(0, n, M32, 3 * n)


def rising(n):
    """Prices in order, which is the worst for a tree that does not balance."""
    yield head(M32)
    for i in range(n):
        yield new(1, i, i + 1, 1)
    for i in range(n):
        yield cancel(i)


def alike(n, step):
    """Ids that differ only in their high bits, or by a fixed step."""
    yield head(M32)
    for i in range(n):
        yield new(0, i * step & M64, 1 + i % 50, 1)
    for i in range(n):
        yield cancel(i * step & M64)


def undone(n):
    """Hashes that end in an odd multiply are undone by its inverse, so
       these ids all land together under the usual multipliers."""
    yield head(M32)
    for m in (0x9E3779B97F4A7C15, 0xFF51AFD7ED558CCD, 0xBF58476D1CE4E5B9):
        inv = pow(m, -1, 2 ** 64)
        for i in range(n):
            yield new(0, i * inv & M64, 9, 1)
        for i in range(n):
            yield cancel(i * inv & M64)


def churn(n):
    """Few orders open, for a long time: memory must not grow."""
    yield head(1000)
    block = b"".join(new(i % 2, i, 100 + 100 * (i % 2), 5) for i in range(500))
    block += b"".join(amend(i, 101 + 98 * (i % 2), 7) for i in range(500))
    block += b"".join(cancel(i) for i in range(500))
    for _ in range(n // 1500):
        yield block


def rejected(n):
    """A full book, and a flood that it turns away. Cancels still work."""
    yield head(10)
    for i in range(10):
        yield new(0, i, 5, 5)
    for i in range(n):
        yield new(i % 2, 100 + i, 5, 5)
    yield cancel(3) + new(0, 3, 5, 5) + new(0, 11, 5, 5) + amend(4, 9, 9)


def garbage(seed, n):
    r = random.Random(seed)
    yield head(50)
    for _ in range(n):
        k = r.randint(1, 3)
        yield bytes([k]) + (bytes([r.randrange(4)]) if k == 1 else b"") + (
            r.choice((b"\0" * 7 + bytes([r.randrange(4)]), r.randbytes(8))))
        if k != 2:
            yield r.randbytes(8) if r.random() < 0.5 else \
                bytes([r.randrange(3), 0, 0, 0, r.randrange(3), 0, 0, 0])
    yield r.randbytes(40)


ENDS = [new(0, 1, 5, 5), cancel(1), amend(1, 5, 5)]
CASES = {
    "day": lambda: day(5000000),
    "right-day": lambda: day(200000, 2),
    "right-same-price": lambda: [
        head(9), new(1, 1, 10, 5), new(1, 2, 10, 5), new(1, 3, 9, 5),
        new(0, 4, 10, 12), new(0, 5, 10, 9)],
    "right-amend-place": lambda: [
        head(9), new(1, 1, 10, 5), new(1, 2, 10, 5), new(1, 3, 10, 5),
        amend(1, 10, 5), amend(2, 10, 6), amend(3, 10, 2), new(0, 9, 10, 9)],
    "right-amend-trades": lambda: [
        head(3), new(1, 1, 10, 5), new(0, 2, 8, 5), new(0, 3, 7, 5),
        amend(2, 11, 9), amend(3, 11, 1), amend(1, 7, 4), cancel(1)],
    "right-amend-full": lambda: [
        head(2), new(0, 1, 5, 5), new(1, 2, 9, 5), amend(1, 6, 50),
        new(1, 3, 6, 1), amend(1, 9, 7), new(1, 3, 6, 1)],
    "right-reuse": lambda: [
        head(5), new(0, 1, 5, 5), new(1, 2, 5, 5), new(1, 1, 5, 5),
        cancel(1), cancel(1), new(0, 1, 4, 4), new(1, 1, 4, 4)],
    "right-checks": lambda: [
        head(1), new(2, 1, 0, 0), new(0, 1, 0, 1), new(1, 1, 1, 0),
        new(0, 1, 5, 5), new(0, 1, 5, 5), new(1, 2, 5, 5), new(2, 1, 5, 5),
        new(0, 1, 0, 5), amend(9, 0, 1), amend(9, 1, 1), amend(1, 0, 0)],
    "right-empty-book": lambda: [head(7)],
    "hard-nothing": lambda: [],
    "hard-half-header": lambda: [b"\1\2\3"],
    "hard-limit-0": lambda: [head(0), new(0, 1, 5, 5), new(3, 1, 5, 5),
                             cancel(1)],
    "hard-bad-first": lambda: [head(9), b"\0", new(0, 1, 5, 5)],
    "hard-bad-later": lambda: [head(9), new(0, 1, 5, 5), b"\xff" * 99],
    "hard-largest": lambda: [
        head(M32), new(1, M64, M32, M32), new(1, 0, M32, M32),
        new(1, M64 - 1, M32, M32), new(0, 1, M32, M32), new(0, 2, M32, 7),
        new(0, 3, M32 - 1, M32), new(0, 4, M32 - 1, M32)],
    "hard-largest-value": lambda: [
        head(9), *[m for i in range(6) for m in (
            new(1, i, M32, M32), new(0, 9, M32, M32))], new(1, 7, 1, 1),
        new(0, 8, 1, 1)],
    "hard-one-price": lambda: one_price(1000000),
    "hard-many-prices": lambda: many_prices(1000000),
    "hard-rising": lambda: rising(1000000),
    "hard-ids-high-bits": lambda: alike(400000, 2 ** 44),
    "hard-ids-step": lambda: alike(400000, 2 ** 20),
    "hard-ids-undone": lambda: undone(200000),
    "hard-churn": lambda: churn(15000000),
    "hard-rejected": lambda: rejected(2000000),
}
for s in range(12):
    CASES[f"right-mixed-{s}"] = lambda s=s: mixed(
        s, 20000, (5, 30, 300, M32)[s % 4], (12, 60, 2000)[s % 3],
        100, (103, 120, 400)[s // 4], (3, 1000, M32)[s % 3])
for s in range(6):
    CASES[f"hard-garbage-{s}"] = lambda s=s: garbage(s, 3000)
for i, m in enumerate(ENDS):
    for cut in (1, 2, len(m) - 1):
        CASES[f"hard-cut-{i + 1}-{cut}"] = lambda m=m, cut=cut: [
            head(9), new(1, 1, 9, 9), m[:cut]]
# What the entrants are given.
SAMPLES = {
    "1": lambda: [
        head(3), new(1, 1, 101, 10), new(1, 2, 100, 5), new(0, 3, 99, 7),
        new(0, 4, 98, 1), new(0, 5, 0, 1), cancel(8), new(0, 6, 101, 9),
        cancel(3), new(0, 7, 98, 2)],
    "2": lambda: [
        head(10), new(0, 1, 50, 5), new(0, 2, 50, 5), new(0, 3, 50, 5),
        amend(1, 50, 9), amend(2, 50, 3), new(1, 4, 50, 6), amend(3, 60, 1),
        cancel(4)[:5]],
    "3": lambda: mixed(99, 2000, 40, 100, 100, 110, 50),
}


def write(d, name, make):
    with open(os.path.join(d, name + ".in"), "wb") as f:
        buf = []
        for m in make():
            buf.append(m)
            if len(buf) == 65536:
                f.write(b"".join(buf))
                buf = []
        f.write(b"".join(buf))


if __name__ == "__main__":
    os.makedirs(sys.argv[1], exist_ok=True)
    pick = sys.argv[2:] or CASES
    for name in pick:
        write(sys.argv[1], name, {**CASES, **SAMPLES}[name])
