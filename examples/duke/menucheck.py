"""The menus and the title, beside the original's.

    menucheck.py MENUCHECK REFGAME GRP [PRESSES]

With the whole game, FULL=1 tells the original so, and ATOMIC=1 that it is the
later edition. MANY=1 is that there is somebody else to play against.

Both are given the same presses, at random, from the first menu and from the one
with a game going on. After each: what was heard, which page and line, what
came of it, and every picture on the screen with where and how. The maps of
somebody's own are twenty made-up names, listed as the original lists them for
several players. The three games saved are
`refgame`'s own; it shows how they looked at half the size, two lines higher up,
and is run where it can leave them."""

import os
import random
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LINES = (0, 50, 600, 100, 110, 200, 300, 351, 602, 700, 10000, 10001)


def rows(b, n):
    """What came after each press, as the two of them write it."""
    v, at, out = struct.unpack(f"<{len(b) // 4}i", b[:len(b) // 4 * 4]), 0, []
    for _ in range(n):
        deed, heard = v[at], v[at + 2:at + 2 + v[at + 1]]
        at += 2 + v[at + 1]
        up, page, line, episode, k = v[at:at + 5]
        at += 5
        marks = [v[at + 8 * i:at + 8 * i + 8] for i in range(k)]
        at += 8 * k
        out.append((deed, heard, up, page, line, marks, episode))
    return out, v[at:]


def presses(r, n):
    out = []
    for _ in range(n):
        k = r.random()
        out.append((9, 0, 0, r.choice((200, 200, 300, 351, *(602, 602, 602) * MINE, *(600, 600, 600) * MANY, 700, 10000, 15001)), 0) if k < .04 else (r.randrange(1, 5), 0, 0, 0, 0) if k < .4 else
                   (0, 1, 0, 40, 0) if k < .65 else (0, 0, 1, 41, 0) if k < .7 else
                   (0, 0, 0, 42, 0) if k < .73 else (0, 0, 0, 0, r.randrange(33, 127)) if k < .85 else
                   (0, 0, 0, r.choice((6, 11, 15, 17, 18, 20, 22, 24, 28, 30, 31, 32, 33, 75, 78)), 0))
    return out


MANY = bool(os.environ.get("MANY"))
MINE = bool(os.environ.get("FULL")) and not MANY    # the shareware plays no maps but its own
SAVES = (300, 351, *range(360, 370), *range(1000, 1010), *range(2000, 2010))
SHOTS = (9213, 9215)                          # `refgame` has room for more tiles


def like_ours(page, marks):
    """The original's, less what it draws off the edge."""
    if page in SAVES:
        marks = [m[:2] + (65536,) + m[3:4] + (6141,) + m[5:] if m[4] in SHOTS else
                 m[:1] + (m[1] + 131072,) + m[2:] if m[1] >> 16 in (156, 168) and m[4] < 2940 else m for m in marks]
    if MANY and page in (300, *range(1000, 1010)):   # MENUES.C has how many there are now, and JFDuke how many there were
        marks = [m[:4] + (m[4] + 1,) + m[5:] if m[:2] == (134 << 16, 158 << 16) else m for m in marks]
    marks = [m[:2] + (65600,) + m[3:] if m[4] == 2465 else m for m in marks]    # as GAME.C has the bar of names
    return sorted(m[:7] + (m[7] & 127,) for m in marks if page != 602 or m[0] >= 0)


def main():
    ours, theirs, path = sys.argv[1:4]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 4000
    front = b"".join(open(p, "rb").read() for p in
                     (path, os.path.join(HERE, "duke.glsl"), os.path.join(HERE, "menu.txt")))
    bad = 0
    for going in (0, 1):
        ps = presses(random.Random(going), n)
        raw = b"".join(struct.pack("<5i", *p) for p in ps)
        got, _ = rows(subprocess.run([theirs, path, "menu", str(going)], input=raw,
                                     capture_output=True, timeout=300, cwd=tempfile.mkdtemp()).stdout, n)
        mine, rest = rows(subprocess.run([ours], input=front + raw + struct.pack("<2i", going + 2 * MANY, n),
                                         capture_output=True, timeout=300).stdout, n)
        same, pages, deeds = 0, set(), set()
        for i, (a, b) in enumerate(zip(mine, got)):
            page = b[3] if b[2] and not b[0] else (50 if going else 0)
            x = a[:4] + ((a[4],) if a[3] in LINES and a[2] else ()) + (a[6], sorted(a[5]))
            y = b[:4] + ((b[4],) if b[3] in LINES and b[2] else ()) + (b[6], like_ours(page, b[5]))
            if b[0]:                              # the page left behind is nobody's business
                x, y = (x[0], x[1], x[-2], x[-1]), (y[0], y[1], y[-2], y[-1])
            if x == y:
                same += 1
                pages.add(page)
                deeds.add(b[0])
            elif bad < 5:
                bad += 1
                print(i, ps[i], a[:5], b[:5], [m for m in x[-1] if m not in y[-1]][:3],
                      [m for m in y[-1] if m not in x[-1]][:3])
        print(f"{'a game going on' if going else 'the first menu'}: {same} of {n} the same; "
              f"pages {sorted(pages)}, deeds {sorted(deeds)}")
        bad += same != n
    v = subprocess.run([theirs, path, "logo"], capture_output=True, timeout=300).stdout
    v, at, seen, told = struct.unpack(f"<{len(v) // 4}i", v), 0, {}, 0
    while at < len(v):
        clock, k = v[at:at + 2]
        noises = v[at + 2:at + 2 + k]
        at += 2 + k
        ms = [v[at + 1 + 8 * i:at + 9 + 8 * i] for i in range(v[at])]
        at += 1 + 8 * v[at]
        if any(m[4] == 2493 for m in ms):         # what a film before it made is not the title's
            told += noises.count(14) + noises.count(244)
            seen[clock] = told, set(ms)
    at = same = 0
    for clock in range(980):
        booms, k = rest[at:at + 2]
        ms = {rest[at + 2 + 8 * i:at + 10 + 8 * i] for i in range(k)}
        at += 2 + 8 * k
        same += seen.get(clock) == (booms, ms)
    print(f"the title: {same} of {len(seen)} the same")
    return bad or same != len(seen) or same < 900


sys.exit(bool(main()))
