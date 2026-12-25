"""Play it.

    duke.py DUKE GRP [MAP] [SKILL] [FRAMES]

MAP is one of the game's, E1L1.MAP, or a file of somebody's own. Those there are
beside the GRP, or in the folder MAPS names, are in the menu too. As with the
original, that wants the full game.

PLAYERS is how many play, up to 8, all but the first of them by themselves; COOP is 1
for all on one side and 2 for nothing coming back, and FFIRE=1 lets friends be hurt.

    duke.py DUKE GRP [MAP] [SKILL] --host 3
    duke.py DUKE GRP --join ADDRESS

are for people at machines of their own: the first waits for the others, and what it
says is what is played. --name is what you are called, and --port another than 23513.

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
import argparse
import os
import struct
import subprocess
import sys
import threading

import relay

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


def songs(grp):
    """The songs in an archive, in one of their own."""
    head, body, at = b"", b"", 16 + 16 * struct.unpack_from("<I", grp, 12)[0]
    for i in range((at - 16) // 16):
        name, size = struct.unpack_from("<12sI", grp, 16 + 16 * i)
        if grp[at:at + 4] == b"MThd":
            head += struct.pack("<12sI", name, size)
            body += grp[at:at + size]
        at += size
    return b"KenSilverman" + struct.pack("<I", len(head) // 16) + head + body


def tables(font):
    """A SoundFont but for its samples, and where those are and how many bytes."""
    lists, at, size = b"", 0, 0
    with open(font, "rb") as f:
        head = f.read(12)
        if head[:4] != b"RIFF" or head[8:] != b"sfbk":
            return b"", 0, 0
        while len(h := f.read(12)) == 12:
            name, n, kind = struct.unpack("<4sI4s", h)
            end = f.tell() - 4 + n + n % 2
            if name == b"LIST" and kind == b"pdta":
                lists += h + f.read(n - 4)
            elif name == b"LIST" and kind == b"sdta":
                while f.tell() < end and len(h := f.read(8)) == 8:
                    kind, n = struct.unpack("<4sI", h)
                    if kind == b"smpl":
                        at, size = f.tell(), n
                    f.seek(n + n % 2, 1)
            f.seek(end)
    # two bytes of samples, as there have to be some
    lists += struct.pack("<4sI4s4sI", b"LIST", 14, b"sdta", b"smpl", 2) + bytes(2)
    return struct.pack("<4sI4s", b"RIFF", 4 + len(lists), b"sfbk") + lists, at, size


def feed(pipe, given, more):
    """`given` is emptied as it goes, as nobody wants it again."""
    try:
        while given:
            data = given.pop(0)
            if isinstance(data, bytes):
                pipe.write(data)
                continue
            path, at, left = data
            with open(path, "rb") as f:
                f.seek(at)
                while left and (data := f.read(min(left, 1 << 16))):
                    pipe.write(data)
                    left -= len(data)
        pipe.flush()
        if not more:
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


def keep(pipe, folder, back, table):
    """Each file it writes, until there are no more. An old one is there until the new
    one is whole. 13 is what this player does, and the answer is what everybody does."""
    while head := exactly(pipe, 8):
        spot, size = struct.unpack("<2I", head)
        game = exactly(pipe, size)
        if spot == 13 and table:
            table.mine(game)
            try:
                back.write(table.ticks())
                back.flush()
            except BrokenPipeError:
                return
            continue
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


def given(grp, folder, beside, names, me, board, own, theirs, name, skill, frames, font):
    """All the game is given to begin with, in pieces: bytes, or a file, where in it, and
    how much. `me` has 256 on it if the others are at machines of their own."""
    demos = [found(grp, f"DEMO{n}.DMO", folder, beside) for n in (1, 2, 3)]
    saves = [found(b"", n, folder) for n in NAMES[:11]]
    front = (grp + open(os.path.join(HERE, "duke.glsl"), "rb").read()
             + open(os.path.join(HERE, "menu.txt"), "rb").read())
    loud = found(b"", "DUKE.RTS", folder, beside)
    front += loud + b"".join(names).ljust(96, b"\0") + struct.pack("<2I", me, len(loud))
    back = b"".join(demos) + b"".join(saves) + bytes(16000)
    if board is None:
        board = maps(os.environ.get("MAPS", beside), own, MOST - len(front) - len(back) - 4096)
    data = (front + board + back
            + struct.pack("<13I", *map(len, saves), len(board), theirs) + name.encode().ljust(12, b"\0") + struct.pack("<5I", skill, frames, *map(len, demos)))
    data = struct.pack("<I", len(data)) + data
    font = os.environ.get("FONT", FONT)
    music, at, size = tables(font) if font and os.path.exists(font) else (b"", 0, 0)
    music = songs(grp) + music if size else b""
    return [data, struct.pack("<I", len(music)) + music + struct.pack("<I", size)] + [(font, at, size)] * bool(size)


def asked():
    p = argparse.ArgumentParser(usage=__doc__.split("\n\n")[1].strip())
    p.add_argument("exe")
    p.add_argument("grp")
    p.add_argument("map", nargs="?")
    p.add_argument("skill", nargs="?", type=int)
    p.add_argument("frames", nargs="?", type=int, default=0)
    p.add_argument("--host", type=int, choices=range(2, 9), metavar="PLAYERS")
    p.add_argument("--join", metavar="ADDRESS")
    p.add_argument("--port", type=int, default=relay.PORT)
    p.add_argument("--name", default=os.environ.get("NAME", ""))
    return p.parse_args()


def main():
    a = asked()
    grp, frames, own = a.grp, a.frames, None
    beside = os.path.dirname(os.path.abspath(grp))
    folder = os.environ.get("SAVES", beside)
    grp = open(grp, "rb").read()
    names, table, board = [relay.called(a.name)], None, None
    try:
        if a.join:
            table, names, what = relay.join(a.join, a.name, grp, a.port)
            skill, theirs, name = struct.unpack_from("<2I12s", what)
            board, name = what[20:], name.rstrip(b"\0").decode("ascii", "replace")
        else:
            name, skill = a.map or "E1L1.MAP", a.skill if a.skill is not None else 2 if a.map else 0
            many, kind, hurts = (int(os.environ.get(k, d)) for k, d in (("PLAYERS", 1), ("COOP", 0), ("FFIRE", 0)))
            many = a.host or min(many, 8)
            if many > 1:
                skill = skill % 16 + 16 * (many - 1) + 512 * (kind % 3) + 2048 * bool(hurts)
            own = name if os.path.isfile(name) else None
            theirs, name = int(bool(own)), "E1L1.MAP" if own else name
            if own and not found(grp, "E2L1.MAP"):
                raise SystemExit(f"{own}: the shareware plays no maps but its own")
            if a.host:
                board = maps(os.environ.get("MAPS", beside), own, MOST - len(grp) - (1 << 25))
                what = struct.pack("<2I12s", skill, theirs, name.encode()) + board
                table, names = relay.host(a.host, a.name, what, grp, a.port)
    except (OSError, relay.Refused) as e:
        raise SystemExit(f"{a.join or 'host'}: {e}")
    except KeyboardInterrupt:
        raise SystemExit("\nnobody is waiting any more")
    data = given(grp, folder, beside, names, 256 + table.me if table else 0, board, own, theirs, name, skill,
                 0 if table else frames, os.environ.get("FONT", FONT))
    del grp, board
    if frames and not table:
        p = subprocess.Popen([a.exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        threading.Thread(target=feed, args=(p.stdin, data, False), daemon=True).start()
        times, said = p.stdout.read(), p.stderr.read().decode()
        code = p.wait()
    else:
        p = subprocess.Popen([a.exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        threading.Thread(target=feed, args=(p.stdin, data, table), daemon=True).start()
        if table:
            table.start()
        keep(p.stdout, folder, p.stdin, table)
        if table:
            table.close()
        code, said = p.wait(), ""
    if code:
        raise SystemExit(f"exit {code} {said}")
    if frames and not table:
        at = struct.unpack(f"<{len(times) // 4}I", times)
        took = sorted(b - a for a, b in zip(at, at[1:]))
        print(f"{name}: {len(at)} frames, {1000 * (len(at) - 1) / (at[-1] - at[0]):.0f} a second; "
              f"half took {took[len(took) // 2]} ms or less, 99 in 100 {took[len(took) * 99 // 100]}, "
              f"the worst {took[-1]}")


if __name__ == "__main__":
    main()
