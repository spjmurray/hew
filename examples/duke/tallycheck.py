"""What is up between levels, beside the original's.

    tallycheck.py TALLYCHECK REFGAME GRP

`refgame` has the released `dobonus`, word for word: it is given a level, how it
was done and when keys are pressed, and writes every page it draws. The same
clocks are then given to ours. Each page is the same pictures in the same
places in the same order, and the same noises made by then."""

import os
import random
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GONE = 1000000000
# what is heard at each step: the end of the monster, then how it was done
CRIES = {1: [230], 2: [109, 69], 3: [56]}
KNOCKS = {2: [14], 3: [244], 4: [14], 6: [14], 7: [169, 195]}


def pages(b):
    v, at, out = struct.unpack(f"<{len(b) // 4}i", b), 0, []
    while v[at] != -1:
        clock, n = v[at], v[at + 1]
        heard = list(v[at + 2:at + 2 + n])
        at += 2 + n
        k = v[at]
        out.append((clock, heard, [v[at + 1 + 8 * i:at + 9 + 8 * i] for i in range(k)]))
        at += 1 + 8 * k
    return out


def plain(marks):
    """What is drawn, less what the original reads past the end of its table for."""
    return [m[:7] + (m[7] & 127,) for m in marks if 0 <= m[4] < 9216]


def main():
    ours, theirs, path = sys.argv[1:4]
    front = b"".join(open(p, "rb").read() for p in
                     (path, os.path.join(HERE, "duke.glsl"), os.path.join(HERE, "menu.txt")))
    r, total, same, told, seen = random.Random(4), 0, 0, 0, set()
    for go in range(54):
        many = go - 38 if go >= 40 and go < 47 else go - 45 if go >= 47 else 0
        full = go % 2
        episode, last = (go // 2 % 3, r.randrange(1, 12)) if full else (0, r.randrange(1, 7))
        end = int(go % 4 < 2 and episode == 0)
        how = [r.choice((0, 25, 26, 1559, 1560, r.randrange(200000))), r.randrange(130), r.randrange(130),
               0, r.randrange(12), r.randrange(1, 5)]
        how[3] = r.randrange(how[4] + 1)
        keys = sorted(r.randrange(20, 2500) for _ in range(6))
        step = r.choice((1, 3, 7))
        got = pages(subprocess.run(
            [theirs, path, "tally", *map(str, (episode, last, *how, end, step, *keys))],
            env=dict(os.environ, **({"FULL": "1"} if full else {}), **({"TOTALS": str(many)} if many else {})), capture_output=True, timeout=100).stdout)
        # The clock is as a page leaves it, and a key moves it once the page is
        # drawn. The first page of each kind comes before its clock starts.
        rows, want, kind, now = [], [], None, 0
        for clock, heard, marks in got:
            pics = {m[4] for m in marks}
            if not pics & ({2456} if many else {3240, 3245, 3260}):
                continue                                  # a picture that waits
            k = many if 2456 in pics else 0 if 3260 in pics else 1
            fresh = k != kind
            now = 0 if fresh else now
            rows.append((k, now % GONE, now >= GONE))
            kind, now = k, 0 if fresh else clock + step
            want.append((heard, plain(marks)))
        raw = b"".join(struct.pack("<3I", *x) for x in rows)
        b = subprocess.run([ours], input=front + raw + struct.pack("<9I", episode, last - 1, *how, len(rows)),
                           capture_output=True, timeout=100).stdout
        v, at, was = struct.unpack(f"<{len(b) // 4}i", b), 0, (None, 0)
        for (kind, clock, gone), (heard, marks) in zip(rows, want):
            far, k = v[at], v[at + 1]
            mine = plain([v[at + 2 + 8 * i:at + 10 + 8 * i] for i in range(k)])
            at += 2 + 8 * k
            before = was[1] if was[0] == kind else 0
            far = max(far, before)                      # it goes round again, and is quiet
            noise = [n for s in range(before + 1, far + 1) for n in (KNOCKS if kind else CRIES).get(s, [])]
            was = (kind, far)
            heard = [n for n in heard if n != 249]        # the tune, before the first
            total += 1
            same += mine == marks and noise == heard
            seen |= {kind * 10 + far}
            if (mine != marks or noise != heard) and told < 6:
                told += 1
                print(go, (episode, last), how, (kind, clock, gone), noise, heard,
                      [m for m in mine if m not in marks][:3], [m for m in marks if m not in mine][:3])
    print(f"{same} of {total} pages the same; steps seen: {sorted(seen)}")


if __name__ == "__main__":
    main()
