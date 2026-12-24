#!/usr/bin/env python3
"""Whole songs, a channel at a time, here and through FluidSynth.

    python3 -I examples/duke/songcheck.py ./dry FONT.sf2 SONG.MID...

The sweep plays one note at a time, so nothing in it moves a controller. This
does: each channel is played alone, and the two must have the same loudness
from one tenth of a second to the next.
"""
import importlib.util
import os
import struct
import sys
from concurrent.futures import ThreadPoolExecutor

import numpy as np

spec = importlib.util.spec_from_file_location(
    "synthcheck", os.path.join(os.path.dirname(os.path.abspath(__file__)), "synthcheck.py"))
sc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sc)

FOREIGN = {5, 6, 9, 10, 11, 12, 13, 14}      # EMIDI's other sound cards


def num(b, p):
    v = 0
    while True:
        v = v << 7 | b[p] & 127
        p += 1
        if b[p - 1] < 128:
            return v, p


def solo(b, keep):
    """The song with every other channel's notes gone, their time kept, and
    the tracks for other sound cards out."""
    out, p, used = [], 14, set()
    n = 0
    while p < len(b) and b[p:p + 4] == b"MTrk":
        size = struct.unpack(">I", b[p + 4:p + 8])[0]
        q, end, run, owed, ev, mine = p + 8, p + 8 + size, 0, 0, b"", True
        while q < end:
            d, q = num(b, q)
            owed += d
            s = q
            if b[q] >= 128:
                run = b[q] if b[q] < 240 else run
                st = b[q]
                q += 1
            else:
                st = run
            if st >= 240:
                q += st == 255
                k, q = num(b, q)
                q += k
                body = b[s:q]
            else:
                a = b[q:q + (1 if 192 <= st < 224 else 2)]
                q += len(a)
                body = bytes([st]) + a
                if st & 240 == 176 and a[0] == 110 and a[1] not in (0, 127):
                    mine = mine and a[1] == 0
                if st & 240 == 176 and 110 <= a[0] <= 119:
                    continue
                if st & 240 == 144 and a[1]:
                    used.add(st & 15)
                    if keep is not None and st & 15 != keep:
                        continue
            ev += sc.vlq(owed) + body
            owed = 0
        if mine:
            n += 1
            out.append(b"MTrk" + struct.pack(">I", len(ev)) + ev)
        p = end
    return b[:10] + struct.pack(">H", n) + b[12:14] + b"".join(out), used


def one(exe, font, blob, name, song, chan):
    s, _ = solo(song, chan)
    a, b = sc.ours(exe, blob, s), sc.theirs(font, s)
    n = min(len(a), len(b))
    a, b = a[:n], b[:n]
    wa, wb = sc.windows(a, 4410), sc.windows(b, 4410)
    if wb.max() < 1e-4:
        return name, chan, None
    loud = wb > wb.max() / 30
    d = 20 * np.log10(wa[loud] / wb[loud])
    bal = lambda x: 10 * np.log10((x[:, 0] ** 2).sum() / ((x[:, 1] ** 2).sum() + 1e-9) + 1e-9)
    return name, chan, (np.median(d), np.sqrt(np.mean((d - np.median(d)) ** 2)),
                        bal(a) - bal(b), np.mean(abs(d - np.median(d)) > 3))


def main(exe, font, *songs):
    blob = open(font, "rb").read()
    jobs = []
    for f in songs:
        b = open(f, "rb").read()
        jobs += [(os.path.basename(f), b, c) for c in sorted(solo(b, None)[1])]
    with ThreadPoolExecutor(6) as ex:
        rows = [r for r in ex.map(lambda j: one(exe, font, blob, *j), jobs) if r[2]]
    mid = np.median([r[2][0] for r in rows])
    bad = 0
    for name, chan, (lv, spread, bal, far) in rows:
        off = abs(lv - mid) > 1 or spread > 1.5 or abs(bal) > 1
        bad += off
        if off:
            print(f"{name:14s} ch {chan + 1:2d}  level {lv - mid:+5.1f}  spread {spread:4.1f}  "
                  f"side {bal:+5.1f}  {100 * far:3.0f}% out by 3 dB")
    print(f"{len(rows) - bad} of {len(rows)} channels agree")
    return bad > 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
