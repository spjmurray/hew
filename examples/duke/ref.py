#!/usr/bin/env python3
"""The same report as report.hew, from a reader that shares nothing with it.

    python3 examples/duke/ref.py DUKE3D.GRP > want
    ./report < DUKE3D.GRP > got
    cmp want got

The layouts are the structs in BUILD.H, read by Python's `struct`. It
trusts its input and is only for files that are known to be good.
"""
import struct
import sys

SECTOR = struct.Struct("<HH ii HH Hhb3B Hhb3B Bx hhh")
WALL = struct.Struct("<ii Hhh H HH b5B hhh")
SPRITE = struct.Struct("<iii HH b B B x BB bb H 6h hhh")


def checksum(b):
    h = 0
    for c in b:
        h = (h * 257 + c + 1) % 1000000007
    return h


def line(*fields):
    print(*fields)


def art(i, base, b):
    _, _, first, last = struct.unpack_from("<4i", b)
    n = last - first + 1
    w = struct.unpack_from(f"<{n}h", b, 16)
    h = struct.unpack_from(f"<{n}h", b, 16 + 2 * n)
    anim = struct.unpack_from(f"<{n}I", b, 16 + 4 * n)
    p = 16 + 8 * n
    line("A", i, first, n, base + p + sum(x * y for x, y in zip(w, h)))
    for k in range(n):
        size = w[k] * h[k]
        if size:
            line("T", first + k, w[k], h[k], anim[k], base + p,
                 checksum(b[p:p + size]))
        p += size


def palette(i, b):
    n = struct.unpack_from("<H", b, 768)[0]
    line("L", i, n, checksum(b[770:770 + 256 * n]),
         checksum(b[770 + 256 * n:][:65536]))
    for k in range(256):
        line("C", k, *b[3 * k:3 * k + 3])


def level(i, b):
    head = struct.unpack_from("<iiihH", b, 4)
    p, arrays = 20, []
    for s in (SECTOR, WALL, SPRITE):
        n = struct.unpack_from("<H", b, p)[0]
        p += 2
        arrays.append([s.unpack_from(b, p + s.size * k) for k in range(n)])
        p += s.size * n
    line("M", i, *head, *map(len, arrays))
    for tag, rows in zip("SWP", arrays):
        for k, r in enumerate(rows):
            line(tag, i, k, *r)


def main(path):
    with open(path, "rb") as f:
        d = f.read()
    n = struct.unpack_from("<I", d, 12)[0]
    at = 16 + 16 * n
    for i in range(n):
        raw, size = struct.unpack_from("<12sI", d, 16 + 16 * i)
        name = raw.split(b"\0")[0].decode("latin1")
        b = d[at:at + size]
        line("F", i, name, at, size, checksum(b))
        if name.endswith(".ART"):
            art(i, at, b)
        elif name.endswith(".MAP"):
            level(i, b)
        elif name == "PALETTE.DAT":
            palette(i, b)
        at += size


if __name__ == "__main__":
    main(sys.argv[1])
