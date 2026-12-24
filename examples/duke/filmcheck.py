"""Films, unwound here and by the original's `ANIMLIB.C`.

    filmcheck.py FILMCHECK ANM [FILM...]

`anm` is that file with a `main` that writes the colours and then every
picture. Given `-`, which film and how many pictures, it is `playanm`, and says
when each is shown and what is heard with it. The shareware has no films, so without any named these are made up:
several pages, and every way there is of saying what has changed."""

import os
import random
import struct
import subprocess
import sys
import tempfile


def change(r, kinds):
    """One frame's worth: skips, runs and pixels, short and long."""
    out, at = b"", 0
    while at < 64000:
        n, how = r.choice((1, 5, 100, 127, 128, 255, 1000, 16383)), r.randrange(6)
        n = min(n, 64000 - at, (255, 127, 127, 32767, 16383, 16383)[how])
        kinds.add(how)
        data = bytes(r.randrange(256) for _ in range(n)) if how in (1, 4) else b""
        out += (bytes((0, n, r.randrange(256))) if how == 0 else bytes((n,)) + data if how == 1 else
                bytes((128 + n,)) if how == 2 else struct.pack("<BH", 128, n) if how == 3 else
                struct.pack("<BH", 128, 0x8000 + n) + data if how == 4 else
                struct.pack("<BHB", 128, 0xC000 + n, r.randrange(256)))
        at += n
        if r.random() < .02:
            break
    return out + struct.pack("<BH", 128, 0)


def film(r, frames, kinds):
    pages, first, now = [], 0, []
    for i in range(frames):
        more = r.randrange(9) if r.random() < .3 else 0
        d = struct.pack("<BBH", 66, more > 0, more) + bytes(more + more % 2) + change(r, kinds)
        if not more:
            d = d[:2] + b"\0\0" + d[4:]
        if sum(map(len, now)) + len(d) + 2 * len(now) > 64000 or len(now) > 12:
            pages.append((first, now))
            first, now = i, []
        now.append(d)
    pages.append((first, now))
    head = struct.pack("<4sHHIHH4sHH", b"LPF ", 256, len(pages), frames, 256, 1280, b"ANIM", 320, 200)
    out = bytearray(head.ljust(256, b"\0") + bytes(r.randrange(256) for _ in range(1024)))
    for a, ds in pages:
        out += struct.pack("<3H", a, len(ds), sum(map(len, ds)))
    out = out.ljust(2816, b"\0")
    for a, ds in pages:
        out += (struct.pack("<4H", a, len(ds), sum(map(len, ds)), 0)
                + b"".join(struct.pack("<H", len(d)) for d in ds) + b"".join(ds)).ljust(65536, b"\0")
    return bytes(out)


HERE = os.path.dirname(os.path.abspath(__file__))


def timed(theirs):
    """When each picture is due, and its noises: `cinema.hew`, and `playanm`."""
    sys.path.insert(0, os.path.join(HERE, "..", "..", "interpreter"))
    import hewc
    from hewrun import Interp
    path = os.path.join(HERE, "cinema.hew")
    it, same, total = Interp(hewc.program(path)[0], path), 0, 0
    for n in range(11):
        out = subprocess.run([theirs, "-", str(n), "200"], capture_output=True, text=True).stdout
        for row in filter(None, out.split("\n")):
            clock, i, *heard = map(int, row.split())
            mine = [-1] * it.call("hushes", [n, i]) + [k for k in (it.call("noise", [n, i]), it.call("besides", [n, i])) if k < 450]
            same += it.call("due", [n, clock]) == i and it.call("due", [n, clock - 1]) == i - 1 and mine == heard
            total += 1
    print(f"{same} of {total} on time, with the same noises")


def main():
    ours, theirs, *films = sys.argv[1:]
    kinds, r, same, total = set(), random.Random(8), 0, 0
    made = [open(p, "rb").read() for p in films] or [film(r, n, kinds) for n in (2, 3, 40, 90)]
    for b in made:
        with tempfile.NamedTemporaryFile() as f:
            f.write(b)
            f.flush()
            want = subprocess.run([theirs, f.name], capture_output=True, timeout=100).stdout
        got = subprocess.run([ours], input=b, capture_output=True, timeout=100).stdout
        n = (len(want) - 768) // 64000
        ok = sum(got[768 + 64000 * i:][:64000] == want[768 + 64000 * i:][:64000] for i in range(n))
        print(f"{n} pictures, {ok} the same; colours {'the same' if got[:768] == want[:768] else 'different'}"
              f"{'' if len(got) == len(want) else '; not as many'}")
        same, total = same + ok, total + n
    print(f"{same} of {total}" + (f"; {len(kinds)} of 6 ways used" if kinds else ""))
    timed(theirs)


if __name__ == "__main__":
    main()
