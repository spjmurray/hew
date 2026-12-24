"""The rules as compiled here and as the original compiles them.

    concheck.py CONCHECK REFCON GRP

REFCON writes the same numbers out of the original's `script`,
`actorscrptr` and sound tables.
"""
import subprocess
import sys

import numpy as np


def main():
    exe, ref, grp = sys.argv[1:4]
    ours = np.frombuffer(subprocess.run([exe], stdin=open(grp, "rb"), capture_output=True).stdout, "<i4")
    want = np.frombuffer(subprocess.run([ref, grp, "con"], capture_output=True).stdout, "<i4")
    print(f"fault {ours[0]} at {ours[1]}")
    a, b = ours[2], want[0]
    print(f"cells: {a} for {b}")
    n = min(a, b)
    x, y = ours[3:3 + n], want[1:1 + n]
    off = np.flatnonzero(x != y)
    off = off[off > 0]                         # the first is the original's own length
    print(f"  {n - 1 - len(off)} of {n - 1} the same")
    for i in off[:8]:
        print("   ", i, x[i], y[i], "after", y[max(0, i - 6):i])
    x, y = ours[3 + a:], want[1 + b:]
    print(f"rules' places: {(x[:6144] == y[:6144]).sum()} of 6144, {(y[:6144] >= 0).sum()} with any")
    print(f"sounds: {(x[6144:].reshape(-1, 5) == y[6144:].reshape(-1, 5)).all(1).sum()} of 450")
    if a != b or len(off) or (x != y).any():
        raise SystemExit(1)


main()
