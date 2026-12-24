"""Where a move ends, against where the original's ends.

    movecheck.py MOVECHECK REFMOVE GRP [N]

REFMOVE is the original's own `clipmove`, `pushmove`, `getzrange`,
`hitscan`, `neartag` and `cansee` behind
the same questions, which it also makes up: N random moves a map, starting
within 1024 units of a wall, which is where the trouble is. Prints how many
agree on every number, and the first few that do not.
"""
import os
import struct
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
KINDS = {0: "clipmove", 1: "pushmove", 2: "getzrange", 3: "hitscan", 4: "neartag", 5: "cansee"}


def main():
    exe, ref, grp = sys.argv[1:4]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
    front = open(grp, "rb").read() + open(os.path.join(HERE, "duke.glsl"), "rb").read()
    show = int(os.environ.get("SHOW", 0))
    total = {}
    for e in range(1, 7):
        name = f"E1L{e}.MAP"
        q = subprocess.run([ref, grp, name, str(n), str(e)], capture_output=True).stdout
        qs = np.frombuffer(q, "<i4").reshape(-1, 10).copy()
        for kind, label in KINDS.items():
            if kind not in ASK:
                continue
            qs[:, 0] = kind
            b = qs.tobytes()
            want = subprocess.run([ref, grp, name], input=b, capture_output=True).stdout
            tail = name.encode().ljust(12, b"\0") + struct.pack("<I", len(qs))
            r = subprocess.run([exe], input=front + b + tail, capture_output=True)
            if r.returncode:
                raise SystemExit(f"{name}: exit {r.returncode} {r.stderr.decode()}")
            a = np.frombuffer(r.stdout, "<i4").reshape(-1, 5)
            w = np.frombuffer(want, "<i4").reshape(-1, 5).copy()
            if kind == 0:
                w[:, 4] &= 65535                      # it is held in a short
            if kind == 1:
                # once it is nowhere the original goes on, from sector[-1]
                keep = w[:, 3] != -1
                print(f"    {(~keep).sum()} left the map in the original")
                a, w, qs_ = a[keep], w[keep], qs[keep]
            else:
                qs_ = qs
            same = (a == w).all(1)
            fast = np.abs(qs_[:, 5:7].astype(int)).max(1) >= 2 ** 23
            print(f"    under 512 a step: {same[~fast].mean() * 100:.3f}%, over: "
                  f"{same[fast].mean() * 100:.3f}%")
            got = total.setdefault(label, [0, 0])
            got[0] += same.sum()
            got[1] += len(same)
            off = np.abs(a[:, :3].astype(int) - w[:, :3]).max(1)
            print(f"{name} {label}: {same.sum()} of {len(same)} the same, "
                  f"{(off > 16).sum()} more than a unit of height or 16 across apart")
            for i in np.flatnonzero(~same)[:show]:
                print("   asked", *qs_[i][1:], "\n    ours", *a[i], "\n    want", *w[i])
    for label, (a, b) in total.items():
        print(f"{label}: {a} of {b}, {100 * a / b:.3f}%")


ASK = [int(k) for k in os.environ.get("ASK", "0").split(",")]
main()
