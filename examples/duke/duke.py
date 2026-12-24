"""Play it.

    duke.py DUKE GRP [MAP] [SKILL] [FRAMES]

With FRAMES it plays by itself for that many and says how long each took.
"""
import os
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    exe, grp = sys.argv[1:3]
    name = sys.argv[3] if len(sys.argv) > 3 else "E1L1.MAP"
    skill = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    frames = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    data = (open(grp, "rb").read() + open(os.path.join(HERE, "duke.glsl"), "rb").read()
            + name.encode().ljust(12, b"\0") + struct.pack("<2I", skill, frames))
    r = subprocess.run([exe], input=data, capture_output=bool(frames))
    if r.returncode:
        raise SystemExit(f"exit {r.returncode} {(r.stderr or b'').decode()}")
    if frames:
        at = struct.unpack(f"<{len(r.stdout) // 4}I", r.stdout)
        took = sorted(b - a for a, b in zip(at, at[1:]))
        print(f"{name}: {len(at)} frames, {1000 * (len(at) - 1) / (at[-1] - at[0]):.0f} a second; "
              f"half took {took[len(took) // 2]} ms or less, 99 in 100 {took[len(took) * 99 // 100]}, "
              f"the worst {took[-1]}")


main()
