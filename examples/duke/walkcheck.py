"""Random walks, tick by tick, against the original's.

    walkcheck.py WALKCHECK REFWALK GRP [WALKS] [TICKS]

REFWALK is the lines of `processinput` that move the player, as released,
round the original's engine. Each of WALKS walks a map starts somewhere on a
floor and holds random keys for random times. Nothing is put right between
ticks, so one difference anywhere is a different walk from then on: prints
how many walks agree on all eighteen numbers to the end, and where the first
few part.
"""
import os
import random
import struct
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = "x y z sector angle horiz horizoff vx vy vz bob health ground jump sounds dead seed step".split()
HOLD = [(1, .1), (2, .1), (8, .03), (16, .03), (32, .3), (8192, .02), (16384, .02), (262144, .02)]


def keys(r, ticks):
    """Held keys: each stays as it is for a while, and then may change."""
    out = bytearray()
    state = [0, 0, 0, 0, 0]
    until = [0] * 5
    aim = r.random() < .5
    for t in range(ticks):
        for i in range(5):
            if t < until[i]:
                continue
            until[i] = t + r.choice((1, 5, 20, 60))
            if i == 4:
                state[4] = sum(b for b, p in HOLD if r.random() < p) | (aim << 30)
            elif i == 3:
                state[3] = r.randint(-20, 20) if aim and r.random() < .3 else 0
            elif i == 2:
                state[2] = r.choice((0, 0, 0, 5, -5, 15, -15, 30, -30, r.randint(-127, 127)))
            else:
                state[i] = r.choice((0, 40, 80, 80, -40, -80, 90) if i == 0 else (0, 0, 0, 40, -40, 80, -80))
        out += struct.pack("<5i", *state)
    return bytes(out)


def main():
    exe, ref, grp = sys.argv[1:4]
    walks = int(sys.argv[4]) if len(sys.argv) > 4 else 100
    ticks = int(sys.argv[5]) if len(sys.argv) > 5 else 520
    front = open(grp, "rb").read() + open(os.path.join(HERE, "duke.glsl"), "rb").read()
    show = int(os.environ.get("SHOW", 0))
    good = all_ = 0
    for e in range(1, 7):
        name = f"E1L{e}.MAP"
        r = random.Random(e)
        # starts from the same place `movecheck.py` gets its moves
        q = subprocess.run([os.environ["REFMOVE"], grp, name, str(walks), str(e + 50)],
                           capture_output=True).stdout
        starts = np.frombuffer(q, "<i4").reshape(-1, 10)
        b = b"".join(struct.pack("<6i", *[int(v) for v in s[1:5]], r.randrange(2048), ticks)
                     + keys(r, ticks) for s in starts)
        want = subprocess.run([ref, grp, name], input=b, capture_output=True).stdout
        tail = name.encode().ljust(12, b"\0") + struct.pack("<I", len(b))
        got = subprocess.run([exe], input=front + b + tail, capture_output=True)
        if got.returncode:
            raise SystemExit(f"{name}: exit {got.returncode} {got.stderr.decode()}")
        a = np.frombuffer(got.stdout, "<i4").reshape(-1, ticks, 18)
        w = np.frombuffer(want, "<i4").reshape(-1, ticks, 18).copy()
        w[:, :, 14] &= 65535
        dead = w[:, :, 15] | a[:, :, 15]
        same = (a == w).all(2)
        # from the tick a player dies, only that they did
        same |= (w[:, :, 15] == 1) & (a[:, :, 15] == 1)
        whole = same.all(1)
        good += whole.sum()
        all_ += len(whole)
        moved = np.abs(w[:, -1, :2] - w[:, 0, :2]).max(1)
        print(f"{name}: {whole.sum()} of {len(whole)} walks the same to the end; "
              f"{(dead[:, -1] == 1).sum()} died, half went over {int(np.median(moved))}")
        for i in np.flatnonzero(~whole)[:show]:
            t = int(np.flatnonzero(~same[i])[0])
            print(f"   walk {i} tick {t}:", ", ".join(
                f"{NAMES[k]} {a[i, t, k]} for {w[i, t, k]}" for k in range(18) if a[i, t, k] != w[i, t, k]),
                "| before:", *w[i, t - 1] if t else "")
    print(f"{good} of {all_} walks, {100 * good / all_:.2f}%")


main()
