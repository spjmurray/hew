"""A level played by the hew engine and by the original, side by side.

    worldcheck.py WORLDCHECK REFGAME GRP [TICKS] [SKILL] [PEACE]

The original is `refgame`: it takes a level, a skill, whether there are no
monsters, and five numbers a tick, and writes a line for the state before the
first tick and after each. DUMP=t makes either write the whole world after
tick t. Prints, for each map, how many ticks were the same, and what was
different first."""

import os
import random
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LINE = 24
SECTOR = ("ceil_z floor_z ceil_stat floor_stat ceil_pic ceil_slope ceil_shade ceil_pal ceil_x ceil_y "
          "floor_pic floor_slope floor_shade floor_pal floor_x floor_y lotag hitag extra").split()
WALL = ("x y stat pic over_pic shade pal x_repeat y_repeat x_pan y_pan lotag hitag extra").split()
THING = ("status x y z stat pic shade pal clip x_repeat y_repeat x_off y_off sector angle owner x_vel "
         "y_vel z_vel lotag hitag extra moved turn keep sleep a b c d e f").split()
FIELD = {0: "x", 1: "y", 2: "z", 3: "sector", 4: "angle", 5: "horizon", 6: "tilt", 7: "vx", 8: "vy",
         9: "vz", 10: "sink", 11: "health", 12: "grounded", 13: "weapon", 14: "kick",
         15: "access", 16: "seed", 17: "sectors", 18: "walls",
         19: "things", 20: "shots", 21: "shield", 23: "dead"}


def ticks(level, n):
    """A player who wanders, uses things, and sometimes shoots."""
    r = random.Random(level)
    out, turn, left = [], 0, 0
    ahead = aside = 0
    for _ in range(n):
        if left == 0:
            left = r.randrange(5, 60)
            turn = r.choice((0, 0, 0, 8, -8, 24, -24))
            ahead = r.choice((0, 40, 80, 80, 80, -40))
            aside = r.choice((0, 0, 0, 40, -40))
        left -= 1
        bits = (1 << 29 if r.random() < .08 else 0) | (1 if r.random() < .03 else 0)
        out.append((ahead, aside, turn, 0, bits))
    return b"".join(struct.pack("<5i", *t) for t in out)


def ours(prog, grp, level, skill, peace, play, dump):
    n = len(play) // 20
    tail = b"E1L%d.MAP" % (level + 1) + struct.pack("<4i", skill, peace, dump, n)
    p = subprocess.run([prog], input=grp + play + tail, capture_output=True, timeout=300)
    return p.returncode, p.stdout


def theirs(prog, path, level, skill, peace, play, dump):
    env = dict(os.environ)
    env.pop("DUMP", None)
    if dump >= 0:
        env["DUMP"] = str(dump)
    p = subprocess.run([prog, path, str(level), str(skill), str(peace)], input=play,
                       capture_output=True, timeout=300, env=env)
    return p.stdout


def ints(b):
    return struct.unpack(f"<{len(b) // 4}i", b[:len(b) // 4 * 4])


def named(at, ns, nw):
    if at < 2:
        return "size", at, 0
    at -= 2
    for what, n, fields in (("sector", ns, SECTOR), ("wall", nw, WALL), ("thing", 4096, THING)):
        if at < n * len(fields):
            return what, at // len(fields), fields[at % len(fields)]
        at -= n * len(fields)
    return "end", at, 0


def explain(a, b, show):
    a, b = ints(a), ints(b)
    if len(a) != len(b):
        print(f"      sizes {len(a)} and {len(b)}")
    ns, nw = b[0], b[1]
    base = 2 + ns * len(SECTOR) + nw * len(WALL)
    wrong = [i for i in range(min(len(a), len(b))) if a[i] != b[i]]
    kinds = {}
    for i in wrong:
        what, n, f = named(i, ns, nw)
        kinds.setdefault((what, f), []).append((n, a[i], b[i]))
    print(f"      {len(b) - len(wrong)} of {len(b)} numbers the same")
    for (what, f), v in sorted(kinds.items(), key=lambda k: -len(k[1]))[:show]:
        more = ""
        if what == "thing":
            more = " pictures " + str(sorted({b[base + n * 32 + 5] for n, _, _ in v})[:8])
        print(f"      {what}.{f}: {len(v)}, as {v[0][0]}: {v[0][1]} not {v[0][2]}{more}")


def main():
    prog, ref, path = sys.argv[1:4]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    skill = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    peace = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    show = int(os.environ.get("SHOW", 12))
    levels = [int(x) for x in os.environ.get("LEVELS", "0,1,2,3,4,5").split(",")]
    grp = open(path, "rb").read() + open(os.path.join(HERE, "duke.glsl"), "rb").read()
    good = total = 0
    for level in levels:
        play = ticks(level, n)
        a = ours(prog, grp, level, skill, peace, play, -1)
        b = theirs(ref, path, level, skill, peace, play, -1)
        x, y = ints(a[1]), ints(b)
        rows = min(len(x), len(y)) // LINE
        first = next((t for t in range(rows)
                      if any(x[t * LINE + k] != y[t * LINE + k] for k in FIELD)), rows)
        good, total = good + first, total + len(y) // LINE
        if first == len(y) // LINE:
            print(f"E1L{level + 1}: all {first} the same")
            continue
        why = [f"{FIELD[k]} {x[first * LINE + k]} not {y[first * LINE + k]}" for k in FIELD
               if first < rows and x[first * LINE + k] != y[first * LINE + k]]
        print(f"E1L{level + 1}: {first} of {len(y) // LINE} the same, code {a[0]}, then "
              + ", ".join(why[:6]))
        if show and first < rows:
            explain(ours(prog, grp, level, skill, peace, play, first)[1],
                    theirs(ref, path, level, skill, peace, play, first), show)
    print(f"{good} of {total} ticks")


if __name__ == "__main__":
    main()
