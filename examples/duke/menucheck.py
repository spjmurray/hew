"""The menus and the title, beside the original's.

    menucheck.py MENUCHECK REFGAME GRP [PRESSES]

With the whole game, FULL=1 tells the original so, and ATOMIC=1 that it is the
later edition.

Both are given the same presses, at random, from the first menu and from the one
with a game going on. After each: what was heard, which page and line, what
came of it, and every picture on the screen with where and how. What this
version greys out for want of it (options, saving, loading) is looked for in
grey, and `refgame` comes straight back from it."""

import os
import random
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GREY = {0: (83, 99), 50: (83, 99, 115), 100: (140 if os.environ.get("ATOMIC") else 120,)}
LINES = (0, 50, 100, 110)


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
        out.append((r.randrange(1, 5), 0, 0, 0) if k < .45 else (0, 1, 0, 0) if k < .75 else
                   (0, 0, 1, 0) if k < .85 else
                   (0, 0, 0, r.choice((6, 11, 15, 17, 18, 20, 22, 24, 28, 30, 31, 32, 33, 75, 78))))
    return out


def like_ours(page, marks):
    """The original's, with what we have not got in grey."""
    return sorted(m[:6] + (1,) + m[7:] if m[4] >= 2940 and m[7] == 26 and m[1] >> 16 in
                  [y - 12 for y in GREY.get(page, ())] else m for m in marks)


def main():
    ours, theirs, path = sys.argv[1:4]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 4000
    front = b"".join(open(p, "rb").read() for p in
                     (path, os.path.join(HERE, "duke.glsl"), os.path.join(HERE, "menu.txt")))
    bad = 0
    for going in (0, 1):
        ps = presses(random.Random(going), n)
        raw = b"".join(struct.pack("<4i", *p) for p in ps)
        got, _ = rows(subprocess.run([theirs, path, "menu", str(going)], input=raw,
                                     capture_output=True, timeout=300).stdout, n)
        mine, rest = rows(subprocess.run([ours], input=front + raw + struct.pack("<2i", going, n),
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
