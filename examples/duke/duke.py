"""Play it.

    duke.py DUKE GRP [MAP] [SKILL] [FRAMES]

MAP is one of the game's, E1L1.MAP, or a file of somebody's own. Those there are
beside the GRP, or in the folder MAPS names, are in the menu too. As with the
original, that wants the full game.

PLAYERS is how many play, up to 8, all but the first of them by themselves; COOP is 1
for all on one side and 2 for nothing coming back, and FFIRE=1 lets friends be hurt.

With no MAP it starts at the title and its menus, and plays any DEMO1.DMO to
DEMO3.DMO beside the GRP or in it. With FRAMES it plays by itself for that many and says
how long each took.
The ten games that can be saved are HEW0.SAV to HEW9.SAV beside the GRP, or in
the folder that SAVES names, and what is set is HEW.CFG there; F12 leaves a
picture of the screen, DUKE0000.PCX and up. A recording is DEMO1.DMO there, as the
original's was, and the first there was is kept as DEMO1.OLD. They are not the original's, and are never mixed
up with them.
Music is played on the SoundFont that FONT names, and there is none without it.
"""
import os
import struct
import subprocess
import sys
import threading

FONT = "/usr/share/sounds/sf2/FluidR3_GM.sf2"
NAMES = [f"HEW{n}.SAV" for n in range(10)] + ["HEW.CFG", None, "DEMO1.DMO"]
MOST = 1 << 26                                    # all it will be given at once
HERE = os.path.dirname(os.path.abspath(__file__))


def found(grp, name, *folders):
    """What is called that, in the first of the folders that has it, or in the GRP."""
    for f in folders:
        if os.path.exists(os.path.join(f, name)):
            return open(os.path.join(f, name), "rb").read()
    files = struct.unpack_from("<I", grp, 12)[0] if grp[:12] == b"KenSilverman" else 0
    at = 16 + 16 * files
    for i in range(files):
        called, size = struct.unpack_from("<12sI", grp, 16 + 16 * i)
        if called.rstrip(b"\0") == name.encode():
            return grp[at:at + size]
        at += size
    return b""


def short(path):
    """A map's name as the original would have it: eight letters, a dot and three."""
    stem, end = os.path.splitext("".join(os.path.basename(path).upper().split()))
    return stem[:8] + end[:4]


def maps(folder, first, room):
    """The maps of somebody's own, in an archive like the game's, `first` first if there
    is one, and the rest by name. No more than ninety, nor than there is room for."""
    paths = sorted((os.path.join(folder, n) for n in os.listdir(folder) if n.upper().endswith(".MAP")), key=short)
    paths = [first] * bool(first) + [p for p in paths if not first or not os.path.samefile(p, first)]
    head, body = b"", b""
    for p in paths[:90]:
        b = open(p, "rb").read()
        if len(b) <= room - len(body):
            head += short(p).encode("ascii", "replace").ljust(12, b"\0") + struct.pack("<I", len(b))
            body += b
        elif p == first:
            raise SystemExit(f"{p}: too big")
    return b"KenSilverman" + struct.pack("<I", len(head) // 16) + head + body


def feed(pipe, data):
    try:
        pipe.write(data)
        pipe.close()
    except BrokenPipeError:
        pass                                      # it has stopped, and will say why


def spare(folder):
    """The first picture of the screen there is not."""
    n = 0
    while os.path.exists(os.path.join(folder, f"DUKE{n:04}.PCX")):
        n += 1
    return f"DUKE{n:04}.PCX"


def exactly(pipe, n):
    b = b""
    while len(b) < n:
        more = pipe.read(n - len(b))
        if not more:
            return b""
        b += more
    return b


def keep(pipe, folder):
    """Each file it writes, until there are no more. An old one is there until the new
    one is whole."""
    while head := exactly(pipe, 8):
        spot, size = struct.unpack("<2I", head)
        game = exactly(pipe, size)
        if spot > 12 or not game:
            return
        path = os.path.join(folder, spare(folder) if spot == 11 else NAMES[spot])
        try:
            if spot == 12 and os.path.exists(path) and not os.path.exists(path[:-3] + "OLD"):
                os.rename(path, path[:-3] + "OLD")
            with open(path + ".new", "wb") as f:
                f.write(game)
            os.replace(path + ".new", path)
        except OSError as e:
            print(f"not saved: {e}", file=sys.stderr)


def main():
    exe, grp = sys.argv[1:3]
    name = sys.argv[3] if len(sys.argv) > 3 else "E1L1.MAP"
    skill = int(sys.argv[4]) if len(sys.argv) > 4 else 2 if len(sys.argv) > 3 else 0
    many, kind, hurts = (int(os.environ.get(k, d)) for k, d in (("PLAYERS", 1), ("COOP", 0), ("FFIRE", 0)))
    if many > 1:
        skill = skill % 16 + 16 * (min(many, 8) - 1) + 512 * (kind % 3) + 2048 * bool(hurts)
    names = [os.environ.get("NAME", "")] + [""] * 7
    frames = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    beside = os.path.dirname(os.path.abspath(grp))
    folder = os.environ.get("SAVES", beside)
    grp = open(grp, "rb").read()
    demos = [found(grp, f"DEMO{n}.DMO", folder, beside) for n in (1, 2, 3)]
    saves = [found(b"", n, folder) for n in NAMES[:11]]
    own = name if os.path.isfile(name) else None
    if own and not found(grp, "E2L1.MAP"):
        raise SystemExit(f"{own}: the shareware plays no maps but its own")
    front = (grp + open(os.path.join(HERE, "duke.glsl"), "rb").read()
             + open(os.path.join(HERE, "menu.txt"), "rb").read())
    loud = found(b"", "DUKE.RTS", folder, beside)
    front += (loud + b"".join(n.encode("ascii", "replace")[:10].ljust(12, b"\0") for n in names)
              + struct.pack("<2I", 0, len(loud)))
    back = b"".join(demos) + b"".join(saves) + bytes(16000)
    board = maps(os.environ.get("MAPS", beside), own, MOST - len(front) - len(back) - 4096)
    name = "E1L1.MAP" if own else name
    data = (front + board + back
            + struct.pack("<13I", *map(len, saves), len(board), bool(own)) + name.encode().ljust(12, b"\0") + struct.pack("<5I", skill, frames, *map(len, demos)))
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
