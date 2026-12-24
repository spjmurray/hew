"""Play it.

    duke.py DUKE GRP [MAP] [SKILL] [FRAMES]

With no MAP it starts at the title and its menus, and plays any DEMO1.DMO to
DEMO3.DMO beside the GRP. With FRAMES it plays by itself for that many and says
how long each took.
Music is played on the SoundFont that FONT names, and there is none without it.
"""
import os
import struct
import subprocess
import sys

FONT = "/usr/share/sounds/sf2/FluidR3_GM.sf2"
HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    exe, grp = sys.argv[1:3]
    name = sys.argv[3] if len(sys.argv) > 3 else "E1L1.MAP"
    skill = int(sys.argv[4]) if len(sys.argv) > 4 else 2 if len(sys.argv) > 3 else 0
    frames = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    demos = [os.path.join(os.path.dirname(os.path.abspath(grp)), f"DEMO{n}.DMO") for n in (1, 2, 3)]
    demos = [open(d, "rb").read() if os.path.exists(d) else b"" for d in demos]
    grp = open(grp, "rb").read()
    data = (grp + open(os.path.join(HERE, "duke.glsl"), "rb").read()
            + open(os.path.join(HERE, "menu.txt"), "rb").read() + b"".join(demos) + name.encode().ljust(12, b"\0") + struct.pack("<5I", skill, frames, *map(len, demos)))
    data = struct.pack("<I", len(data)) + data
    font = os.environ.get("FONT", FONT)
    if font and os.path.exists(font):
        data += grp + open(font, "rb").read()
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
