"""The renderer against the original's, pixel by pixel.

    framecheck.py FRAMES GRP POSEDIR [W H]

POSEDIR holds, for each map, NAME.poses (lines of "x y z angle horiz
sector") and NAME.ref, the original renderer's 8-bit frames of them, or with
SPRITES set NAME.sref, the same with the sprites in. Prints
how much of each frame is the same colour, to the pixel and allowing for a
pixel either way, which is what an edge landing next door costs.
"""
import concurrent.futures
import glob
import os
import struct
import subprocess
import sys

import numpy as np

# PLAN is the map from above, out of NAME.pref, with `horiz` for how near.
FULL = 2 if os.environ.get("PLAN") else int(bool(os.environ.get("SPRITES")))
# LEAN is how far the head is to one side, in 2048ths of a turn.
LEAN = int(os.environ.get("LEAN", 0)) % 2048
HERE = os.path.dirname(os.path.abspath(__file__))


def render(exe, grp, name, poses, w, h):
    tail = b"".join(struct.pack("<6i", *p) for p in poses)
    tail += name.encode().ljust(12, b"\0") + struct.pack(
        "<4I", len(poses), w, h, FULL + 4 * LEAN)
    r = subprocess.run([exe], input=grp + tail, capture_output=True)
    if r.returncode:
        raise SystemExit(f"{name}: exit {r.returncode} {r.stderr.decode()}")
    return np.frombuffer(r.stdout, np.uint8).reshape(len(poses), h, w)


def near(a, b):
    """Where `a` is a colour `b` has within a pixel."""
    p = np.pad(b, 1, mode="edge")
    hit = np.zeros(a.shape, bool)
    for dy in range(3):
        for dx in range(3):
            hit |= p[dy:dy + a.shape[0], dx:dx + a.shape[1]] == a
    return hit


def main():
    exe, grp, where = sys.argv[1:4]
    w, h = map(int, sys.argv[4:6]) if len(sys.argv) > 4 else (640, 400)
    ext = (".ref", ".sref", ".pref")[FULL]
    data = open(grp, "rb").read() + open(os.path.join(HERE, "duke.glsl"), "rb").read()
    names = sorted(os.path.basename(p)[:-6] for p in glob.glob(where + "/*.poses"))

    def one(n):
        poses = [tuple(map(int, l.split())) for l in open(f"{where}/{n}.poses")]
        ours = render(exe, data, n + ".MAP", poses, w, h)
        ours.tofile(f"{where}/{n}.ours")
        ref = np.fromfile(f"{where}/{n}{ext}", np.uint8).reshape(ours.shape)
        # 255 is what the reference clears to: a hole it never drew
        return n, [((a == b)[b != 255].mean() * 100,
                    near(a, b)[b != 255].mean() * 100)
                   for a, b in zip(ours, ref)]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        got = list(pool.map(one, names))
    for n, rows in got:
        print(n, " ".join(f"{a:.1f}/{b:.1f}" for a, b in rows))
    every = np.array([r for _, rows in got for r in rows])
    print(f"{len(every)} frames: exact {every[:, 0].mean():.2f}% "
          f"(worst {every[:, 0].min():.1f}), within a pixel "
          f"{every[:, 1].mean():.2f}% (worst {every[:, 1].min():.1f})")


main()
