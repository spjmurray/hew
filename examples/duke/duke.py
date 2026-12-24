"""Play it.

    duke.py DUKE GRP [MAP] [SKILL] [FRAMES]

With no MAP it starts at the title and its menus, and plays any DEMO1.DMO to
DEMO3.DMO beside the GRP. With FRAMES it plays by itself for that many and says
how long each took.
The ten games that can be saved are HEW0.SAV to HEW9.SAV beside the GRP, or in
the folder that SAVES names. They are not the original's, and are never mixed
up with them.
Music is played on the SoundFont that FONT names, and there is none without it.
"""
import os
import struct
import subprocess
import sys
import threading

FONT = "/usr/share/sounds/sf2/FluidR3_GM.sf2"
HERE = os.path.dirname(os.path.abspath(__file__))


def feed(pipe, data):
    try:
        pipe.write(data)
        pipe.close()
    except BrokenPipeError:
        pass                                      # it has stopped, and will say why


def exactly(pipe, n):
    b = b""
    while len(b) < n:
        more = pipe.read(n - len(b))
        if not more:
            return b""
        b += more
    return b


def keep(pipe, folder):
    """Each game saved, until there are no more. An old one is there until the new
    one is whole."""
    while head := exactly(pipe, 8):
        spot, size = struct.unpack("<2I", head)
        game = exactly(pipe, size)
        if spot > 9 or not game:
            return
        path = os.path.join(folder, f"HEW{spot}.SAV")
        try:
            with open(path + ".new", "wb") as f:
                f.write(game)
            os.replace(path + ".new", path)
        except OSError as e:
            print(f"not saved: {e}", file=sys.stderr)


def main():
    exe, grp = sys.argv[1:3]
    name = sys.argv[3] if len(sys.argv) > 3 else "E1L1.MAP"
    skill = int(sys.argv[4]) if len(sys.argv) > 4 else 2 if len(sys.argv) > 3 else 0
    frames = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    beside = os.path.dirname(os.path.abspath(grp))
    folder = os.environ.get("SAVES", beside)
    demos, saves = ([open(d, "rb").read() if os.path.exists(d) else b"" for d in ds] for ds in
                    ([os.path.join(beside, f"DEMO{n}.DMO") for n in (1, 2, 3)],
                     [os.path.join(folder, f"HEW{n}.SAV") for n in range(10)]))
    grp = open(grp, "rb").read()
    data = (grp + open(os.path.join(HERE, "duke.glsl"), "rb").read()
            + open(os.path.join(HERE, "menu.txt"), "rb").read() + b"".join(demos)
            + b"".join(saves) + bytes(16000) + struct.pack("<10I", *map(len, saves)) + name.encode().ljust(12, b"\0") + struct.pack("<5I", skill, frames, *map(len, demos)))
    data = struct.pack("<I", len(data)) + data
    font = os.environ.get("FONT", FONT)
    if font and os.path.exists(font):
        data += grp + open(font, "rb").read()
    if frames:
        r = subprocess.run([exe], input=data, capture_output=True)
        code, said = r.returncode, r.stderr.decode()
    else:
        p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        threading.Thread(target=feed, args=(p.stdin, data), daemon=True).start()
        keep(p.stdout, folder)
        code, said = p.wait(), ""
    if code:
        raise SystemExit(f"exit {code} {said}")
    if frames:
        at = struct.unpack(f"<{len(r.stdout) // 4}I", r.stdout)
        took = sorted(b - a for a, b in zip(at, at[1:]))
        print(f"{name}: {len(at)} frames, {1000 * (len(at) - 1) / (at[-1] - at[0]):.0f} a second; "
              f"half took {took[len(took) // 2]} ms or less, 99 in 100 {took[len(took) * 99 // 100]}, "
              f"the worst {took[-1]}")


main()
