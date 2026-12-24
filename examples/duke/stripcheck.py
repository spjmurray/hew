#!/usr/bin/env python3
"""Each channel strip, and the bus, against mixref.py.

    python3 examples/duke/stripcheck.py ./stripcheck

The error is in decibels below the reference.
"""
import subprocess
import sys

import numpy as np

import mixref
from dspcheck import music


def main(exe):
    x = np.round(music() * 2 ** 24)
    worst = 999
    for i, role in enumerate([*mixref.ROLES, "bus"]):
        out = subprocess.run([exe], input=bytes([i]) + x.astype("<i4").tobytes(),
                             capture_output=True, check=True).stdout
        got = np.frombuffer(out, "<i4").reshape(-1, 2) / 2 ** 24
        want = mixref.bus(x / 2 ** 24) if role == "bus" else mixref.strip(x / 2 ** 24, role)
        err = 10 * np.log10(np.mean(want ** 2) / max(np.mean((got - want) ** 2), 1e-30))
        worst = min(worst, err)
        print(f"{role:8s} {err:6.1f} dB")
    return worst < 60


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
