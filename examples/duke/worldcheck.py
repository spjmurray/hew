"""A level played by the hew engine and by the original, side by side.

    worldcheck.py WORLDCHECK REFGAME GRP [TICKS] [SKILL] [PEACE]

The original is `refgame`: it takes a level, a skill, whether there are no
monsters, and five numbers a tick, and writes a line for the state before the
first tick and after each. WILD=1 plays everything the keys can do; DEMO=file plays one of
the recordings the game came with, and HARD=1 with it does so at the hardest skill, where the dead
get up again. DUMP=t makes either write the whole world after
tick t. MONSTERS=BOSS1,BOSS3 puts those in the maps in place of the ones that
are there: the shareware has the rules of most of the later ones. Prints, for each map, how many ticks were the same, and what was
different first. LEVELS=0,3,11 plays only those, where 11 is E2L1.
MACHINES=17,26 plays maps made up of rooms with those effectors in, which the shareware's
do not have: 126 is a split door, and 22 brings a toothed one with it.
PLAYERS=4 has that many, COOP=1 has them on one side and 2 has nothing come back, and
FFIRE=1 lets friends be hurt; ARMED=1 gives them everything.
BACK=1 has it recorded and played back instead, with nothing of the original's: every tick
must come to the same again, and BOTS=1 has the others play for themselves.
ARMS=1 has the player forever changing between the shrinker and what is either side of it."""

import os
import random
import re
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LINE = 27
SECTOR = ("ceil_z floor_z ceil_stat floor_stat ceil_pic ceil_slope ceil_shade ceil_pal ceil_x ceil_y "
          "floor_pic floor_slope floor_shade floor_pal floor_x floor_y lotag hitag extra").split()
WALL = ("x y stat pic over_pic shade pal x_repeat y_repeat x_pan y_pan lotag hitag extra").split()
THING = ("status x y z stat pic shade pal clip x_repeat y_repeat x_off y_off sector angle owner x_vel "
         "y_vel z_vel lotag hitag extra moved turn keep sleep a b c d e f").split()
FIELD = {0: "x", 1: "y", 2: "z", 3: "sector", 4: "angle", 5: "horizon", 6: "tilt", 7: "vx", 8: "vy",
         9: "vz", 10: "sink", 11: "health", 12: "grounded", 13: "weapon", 14: "kick",
         15: "access", 16: "seed", 17: "sectors", 18: "walls",
         19: "things", 20: "shots", 21: "shield", 22: "a flash", 23: "dead", 24: "time", 25: "found", 26: "lean"}


# What the others' rows have where the first one's has sums.
MATE = {16: "thing", 17: "frags", 18: "slips", 19: "the first one's frags", 22: "what is said"}


def deaths(y):
    return sum(y[(r + 1) * LINE - LINE + 17] + y[r * LINE + 18] for r in range(len(y) // LINE - MANY, len(y) // LINE - 1)) \
        + y[(len(y) // LINE - 2) * LINE + 19]


def ticks(level, n, wild=False):
    """A player who wanders, uses things, and sometimes shoots; or a wild one
       who does everything the keys can do."""
    r = random.Random(level + 100 * int(os.environ.get("SEED", 0)))
    out, turn, left = [], 0, 0
    ahead = aside = held = look = 0
    for _ in range(n):
        if left == 0:
            left = r.randrange(5, 60)
            turn = r.choice((0, 0, 0, 8, -8, 24, -24))
            ahead = r.choice((0, 40, 80, 80, 80, -40))
            aside = r.choice((0, 0, 0, 40, -40))
            if wild:
                held = sum(1 << b for b, p in ((0, .15), (1, .15), (2, .4), (3, .05), (4, .05), (5, .5), (6, .03),
                                               (7, .03), (13, .03), (14, .03), (18, .05), (23, .3)) if r.random() < p)
                look = r.choice((0, 0, 0, 5, -5))
        left -= 1
        bits = (1 << 29 if r.random() < .08 else 0) | (1 if r.random() < .03 else 0)
        if wild:
            bits |= held
            if r.random() < .03:
                bits |= r.randrange(1, 13) << 8
            if os.environ.get("ARMS") and r.random() < .15:
                bits = bits & ~3840 | r.choice((7, 7, 7, 6, 11, 12)) << 8
            for b in (12, 15, 16, 19, 20, 22, 24, 25, 27, 28, 30):
                if r.random() < .004:
                    bits |= 1 << b
        out.append((ahead, aside, turn, look, bits))
    return b"".join(struct.pack("<5i", *t) for t in out)


def crowd(level, n):
    """What each of them does, a tick at a time."""
    wild = bool(os.environ.get("WILD"))
    each = [ticks(level + 1000 * k, n, wild) for k in range(MANY)]
    return b"".join(p[20 * t:20 * t + 20] for t in range(n) for p in each)


def unpacked(b):
    """One block of the 1996 packing: whole-width codes, nine bits and up."""
    size, top = struct.unpack_from("<HH", b)
    n, at, wide, now = int.from_bytes(b, "little"), 32, 9, 256
    last, back, out = list(range(256)) + [0] * 65536, [0] * 65792, bytearray()
    while now < top:
        d = n >> at & (1 << wide) - 1
        at += wide
        back[now], text = d, []
        while d >= 256:
            text.append(last[d])
            d = back[d]
        out.append(d)
        out += bytes(reversed(text))
        last[now - 1] = last[now] = d
        now += 1
        if now >= 1 << wide:
            wide += 1
    assert len(out) == size, "not a 1996 recording"
    return out


def recording(path):
    """A shareware DEMOn.DMO: its level, its skill, and its input."""
    d = open(path, "rb").read()
    n, level, skill, at, rows = *struct.unpack_from("<I", d), d[5], d[6], 24, []
    while len(rows) < n:
        last = bytes(10)
        block = min(2520, n - len(rows))
        while block > 0:
            size = struct.unpack_from("<H", d, at)[0]
            got = unpacked(d[at + 2:at + 2 + size])
            at += 2 + size
            for k in range(0, len(got), 10):
                last = bytes(a + b & 255 for a, b in zip(last, got[k:k + 10]))
                rows.append(last)
                block -= 1
    rows = [struct.unpack("<bbhhI", r) for r in rows]
    return d[4] * 11 + level, skill, b"".join(struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in rows)


# From over the shoulder, and the map up: over the picture, or instead of it.
HOW = 6 if os.environ.get("MIRROR") else 48 if os.environ.get("LOCK") else (os.environ.get("OVER", "0") == "1") + 2 * int(os.environ.get("UP", 0)) + {4: 0, 8: 8, 0: 16, 12: 24, 32: 32, 64: 40}[int(os.environ.get("SIZE", 4))]


def called(level):
    """Eleven to an episode, so that 11 is E2L1."""
    return f"E{level // 11 + 1}L{level % 11 + 1}.MAP"


# How many play, by which rules, and whether friends may be hurt.
MANY, KIND, FRIENDS = (int(os.environ.get(k, d)) for k, d in (("PLAYERS", 1), ("COOP", 0), ("FFIRE", 0)))


def ours(prog, grp, level, skill, peace, play, dump):
    n = len(play) // (20 * MANY)
    skill += (MANY - 1) * 16 + (KIND * 512 + FRIENDS * 2048 + 4096 * bool(os.environ.get("ARMED")) + 8192 * bool(os.environ.get("BOTS")) if MANY > 1 else 0)
    tail = called(level).encode().ljust(12, b"\0") + struct.pack("<4i", skill + (256 if os.environ.get("KEEP") else 0), peace | (4 if os.environ.get("FULL") else 0), dump, n)
    p = subprocess.run([prog], input=grp + play + tail, capture_output=True, timeout=300)
    return p.returncode, p.stdout


def theirs(prog, path, level, skill, peace, play, dump):
    env = dict(os.environ)
    env.pop("DUMP", None)
    env.pop("SND", None)
    env.pop("POSE", None)
    env.pop("HUD", None)
    env.pop("PCM", None)
    if dump == -5:
        env["PCM"] = "1"
    env.pop("EYES", None)
    env.pop("MAP", None)
    if dump == -8:
        env["MAP"] = "1"
    elif dump <= -6:
        env["EYES"] = str(-6 - dump)
    if dump in (-3, -4):
        env["HUD" if dump == -4 else "POSE"] = str(1 + HOW)
    if dump == -2:
        env["SND"] = "1"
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


def cues(b):
    out, i, b = [], 0, ints(b)
    while i < len(b):
        out.append([(n, by if by < 4096 else -1) for n, by in zip(b[i + 1:i + 1 + 2 * b[i]:2], b[i + 2:i + 2 + 2 * b[i]:2])])
        i += 1 + 2 * b[i]
    return out


POSE = "x y z stat pic shade pal x_repeat y_repeat angle x_off y_off".split()


def poses(b):
    out, i, b = {}, 0, ints(b)
    while i < len(b):
        n = 3 + 12 * b[i + 2]
        out[b[i:i + 2]] = b[i + 3:i + n]
        i += n
    return out


def huds(b):
    out, i, b = [], 0, ints(b)
    while i < len(b):
        # 128 is that it need not be drawn again, and everything is here
        out.append([(*b[i + 1 + 8 * k:i + 8 + 8 * k], b[i + 8 + 8 * k] & 127) for k in range(b[i])])
        i += 1 + 8 * b[i]
    return out


def charts(b):
    b, out, i = ints(b), {}, 0
    while i < len(b):
        t, n, k = b[i:i + 3]
        i += 3
        out[t] = [b[i + 5 * j:i + 5 * j + 5] for j in range(n)], [b[i + 5 * n + 8 * j:i + 5 * n + 8 * j + 8] for j in range(k)]
        i += 5 * n + 8 * k
    return out


def eyes(b):
    b = ints(b)
    # all but the sector: the original works that out again from the place
    return {b[i]: b[i + 1:i + 6] + b[i + 7:i + 8] for i in range(0, len(b), 8)}


def tapes(b, wide):
    """A line for each player before, then for each tick those and its sound."""
    row_ = LINE * 4 * MANY
    out, at = [(ints(b[:row_]), b"")], row_
    while at + row_ + 4 <= len(b):
        row = ints(b[at:at + row_])
        at += row_
        n = struct.unpack_from("<i", b, at)[0]
        at += 4
        size = n * (4 if wide else 2)
        out.append((row, struct.unpack(f"<{n}{'i' if wide else 'h'}", b[at:at + size])))
        at += size
    return out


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


def peopled(grp, names, seed):
    """The same game, with every monster in its maps turned into one of these."""
    pics = {m[1]: int(m[2]) for m in re.finditer(r"fact (\w+)\(\) -> u32 \{ (\d+) \}",
                                                  open(os.path.join(HERE, "pics.hew"), encoding="utf-8").read())}
    bad = {n for k, n in pics.items() if re.match("LIZTROOP|LIZMAN|PIGCOP|BOSS1|RECON|OCTABRAIN|ROTATEGUN|EGG", k)}
    r, out, n = random.Random(seed), bytearray(grp), struct.unpack_from("<I", grp, 12)[0]
    at = 16 + 16 * n
    for i in range(n):
        name, size = struct.unpack_from("<12sI", grp, 16 + 16 * i)
        if name.rstrip(b"\0").endswith(b".MAP"):
            p = at + 20
            p += 2 + 40 * struct.unpack_from("<H", grp, p)[0]
            p += 2 + 32 * struct.unpack_from("<H", grp, p)[0]
            for k in range(struct.unpack_from("<H", grp, p)[0]):
                q = p + 2 + 44 * k + 14
                if struct.unpack_from("<h", grp, q)[0] in bad:
                    struct.pack_into("<h", out, q, pics[r.choice(names)])
        at += size
    return bytes(out)


def rooms(r, kinds):
    """A map: rooms side by side, every other one with something that moves in it."""
    wide, side = 7, 1536
    ss, ws, things = [], [], []
    tag = lambda: r.randrange(1, 12)

    def put(n, pic, lotag=0, hitag=0, z=None, ang=None, pal=0, shade=0, dx=None, dy=None):
        x, y = n % wide * side, n // wide * side
        things.append(struct.pack("<3i2hbBbB2B2b10h", x + (r.randrange(300, side - 300) if dx is None else dx),
                                  y + (r.randrange(300, side - 300) if dy is None else dy), ss[n][1] if z is None else z,
                                  0, pic, shade, pal, 32, 0, 64, 64, 0, 0, n, 0, r.choice((0, 512, 1024, 1536)) if ang is None else ang,
                                  -1, 0, 0, 0, lotag, hitag, -1))

    for n in range(wide * wide):
        # ceiling, floor, lotag, hitag, extra
        ss.append([r.choice((-40960, -32768, -49152)), r.choice((0, 0, -2048, 2048, 4096)), 0, 0, 0])
    odd = [n for n in range(wide * wide) if n % 2]
    r.shuffle(odd)
    even = [n for n in range(wide * wide) if n % 2 == 0 and n != wide * wide // 2]
    lifts, beasts, jaws, forced, movers = 0, 0, set(), set(), set()
    corners = lambda n: {n - wide - 1, n - wide + 1, n + wide - 1, n + wide + 1}
    while odd:
        kind, n = r.choice(kinds), odd.pop()
        beasts += kind == 5
        if kind == 5 and beasts > 2:                # more fill the table of things with what they fire
            continue
        # What moves takes its neighbours' corners with it, and a lopsided door has the original read before its walls.
        if kind == 126 and movers & corners(n) or kind in (5, 16, 26) and jaws & corners(n):
            kind = 18
        if kind in (5, 16, 26):
            movers.add(n)
        c, on = ss[n], tag()
        c[0], c[1], c[4] = r.choice((-24576, -16384, c[1])), r.choice((0, 1024, c[1])), r.choice((32, 64, 128, 256))
        if r.random() < .6:
            put(n, 2, on)
        if r.random() < .5:
            put(n, 5, r.choice((71, 165, 169, 74)), r.choice((0, 167)))
        if kind == 17:
            lifts += 1
            c[0], hitag = c[1] - 20480, 500 + lifts
            group = [n] + [odd.pop() for _ in range(min(r.choice((1, 1, 2)), len(odd)))]
            for k, m in enumerate(group):
                ss[m][0], ss[m][1], ss[m][2], ss[m][3], ss[m][4] = c[0], c[1], 15, k + 1, c[4]
                put(m, 1, 17, hitag, shade=20 * (k == 0), dx=side // 2, dy=side // 2)
        elif kind == 21:
            hitag = 600 + tag()
            c[2] = 28
            for m in [n] + [odd.pop() for _ in range(min(r.choice((1, 2, 3)), len(odd)))]:
                ss[m][4] = r.choice((8, 16, 40))
                put(m, 1, 21, hitag, z=ss[m][1] + r.choice((-8192, -4096, 4096)), ang=r.choice((1536, 512)))
        elif kind == 22:
            c[2], c[3] = 29, 700 + tag()
            for m in r.sample(even, 2):
                ss[m][4] = r.choice((16, 32, -16))
                put(m, 1, 22, c[3])
        elif kind == 26:
            put(n, 1, 26, 0, shade=r.choice((0, 1)))
        elif kind == 126:
            c[0] = c[1] = -8192
            c[2] = 26
            jaws.add(n)
        elif kind == 19:
            hitag = 800 + n
            forced.add(n)
            put(n, 1, 19, hitag)
            put(n, 1238)
            if odd and not jaws & corners(odd[-1]):
                m = odd.pop()
                movers.add(m)
                ss[m][4] = 32
                put(m, 1, 0, hitag, ang=0)
                put(r.choice(even), 1, 1, hitag, ang=r.choice((0, 1536)))
        elif kind == 18:
            put(n, 1, 18, r.choice((2, 8, 20)), z=r.randrange(-20000, 4000) // 256 * 256, pal=r.choice((0, 1)))
            put(n, 2, tag())
        elif kind == 16:
            put(n, 1, 16, dx=side // 2, dy=side // 2)
            if r.random() < .6:
                put(n, 1088, dx=side // 2, dy=side // 2)
        elif kind == 5:
            put(n, 1, 5, dx=side // 2, dy=side // 2)
            for k in range(3):
                put(r.choice(even), 6, k)
        elif kind == 35:
            c[0] = c[1] - 24576
            put(n, 1, 35, z=c[1] - 8192)
    for _ in range(16):
        put(r.choice(even), 3, tag())
    for _ in range(14):
        put(r.randrange(wide * wide), r.choice((1680, 1680, 2000, 1238, 51, 37, 28)))
    for k in range(16):
        put(r.choice(even), 1405, k % 2)
    # the walls, which a split door has two halves of on its left and right, and nothing past
    first, sides = [], {}
    for n in range(wide * wide):
        first.append(len(ws))
        x, y = n % wide * side, n // wide * side
        far, mid = x + side, y + side // 2
        ring = [(x, y, 0, -1), (far, y, 1, 0), (far, y + side, 0, 1), (x, y + side, -1, 0)]
        if n in jaws:
            ring[2:2] = [(far, mid - 200, 0, 0), (far - 64, mid, 0, 0), (far, mid + 200, 0, 0)]
            ring += [(x, mid + 200, 0, 0), (x + 64, mid, 0, 0), (x, mid - 200, 0, 0)]
        for k, (px, py, ox, oy) in enumerate(ring):
            m = n + oy * wide + ox
            there = (ox or oy) and 0 <= n % wide + ox < wide and 0 <= m < wide * wide and not (ox and {n, m} & jaws)
            if there:
                sides[n, m] = len(ws)
            ws.append([px, py, first[n] + (k + 1) % len(ring), m if there else -1, n])
    out = struct.pack("<4ihhH", 7, wide * side // 2, wide * side // 2, ss[wide * wide // 2][1] - 8192, 0, wide * wide // 2, len(ss))
    for n, (top, z, lotag, hitag, extra) in enumerate(ss):
        out += struct.pack("<2h2i4hb3B2hb5B3h", first[n], sum(w[4] == n for w in ws), top, z, 0, 0, 181, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, lotag, hitag, extra)
    out += struct.pack("<H", len(ws))
    for x, y, after, sector, n in ws:
        stat, over = (85, 230) if n in forced and sector >= 0 else (0, 0)
        out += struct.pack("<2i6hb5B3h", x, y, after, sides[sector, n] if sector >= 0 else -1, sector, stat, 191, over, 0, 0, 8, 8, 0, 0, 0, 0, -1)
    return out + struct.pack("<H", len(things)) + b"".join(things)


def machined(grp, kinds, seed):
    """The same game, with a map of those in place of each of its first episode's."""
    r, n = random.Random(seed), struct.unpack_from("<I", grp, 12)[0]
    at, heads, out = 16 + 16 * n, b"", b""
    for i in range(n):
        name, size = struct.unpack_from("<12sI", grp, 16 + 16 * i)
        b = grp[at:at + size]
        at += size
        if re.match(rb"E1L\d.MAP", name):
            b = rooms(r, kinds)
        heads += struct.pack("<12sI", name, len(b))
        out += b
    return grp[:16] + heads + out


# In the original's order.
WORDS = ("cornholio stuff scotty coords view time unlock cashman items rate skill beta hyper monsters - - todd "
         "showmap kroz allen clip weapons inventory keys debug").split()


def typed(play, word, at):
    """The same play, with a word typed before a tick: it goes over the look."""
    k = at * 20 + 12
    look, = struct.unpack_from("<i", play, k)
    return play[:k] + struct.pack("<I", look & 65535 | word + 1 << 16) + play[k + 4:]


def main():
    prog, ref, path = sys.argv[1:4]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    skill = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    peace = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    show = int(os.environ.get("SHOW", 12))
    levels = [int(x) for x in os.environ.get("LEVELS", "0,1,2,3,4,5").split(",")]
    if os.environ.get("MONSTERS"):
        zoo = tempfile.NamedTemporaryFile(suffix=".grp")
        zoo.write(peopled(open(path, "rb").read(), os.environ["MONSTERS"].split(","), int(os.environ.get("SEED", 0))))
        zoo.flush()
        path = zoo.name
    if os.environ.get("MACHINES"):
        works = tempfile.NamedTemporaryFile(suffix=".grp")
        works.write(machined(open(path, "rb").read(), [int(k) for k in os.environ["MACHINES"].split(",")], int(os.environ.get("SEED", 0))))
        works.flush()
        path = works.name
    grp = open(path, "rb").read() + open(os.path.join(HERE, "duke.glsl"), "rb").read()
    good = total = 0
    plays = [(x, skill, peace, crowd(x, n)) for x in levels]
    if os.environ.get("DEMO"):
        level, skill, play = recording(os.environ["DEMO"])
        plays = [(level, 4 if os.environ.get("HARD") else skill, 2, play)]
    # what is typed and before which tick, as cornholio@50,clip@300
    for c in filter(None, os.environ.get("CHEATS", "").split(",")):
        word, at = c.split("@")
        plays = [(a, s, p, typed(q, WORDS.index(word), int(at))) for a, s, p, q in plays]
    for level, skill, peace, play in plays:
        if os.environ.get("BACK"):
            a = struct.unpack(f"<{len(b) // 4}I", b) if (b := ours(prog, grp, level, skill, peace, play, -9)[1]) else ()
            half = len(a) // 2
            same = sum(x == y for x, y in zip(a[:half], a[half:]))
            good, total = good + same, total + max(half, 1)
            print(f"{called(level)[:-4]}: {same} of {half} ticks the same played back"
                  + ("" if same == half else f", from {next(k for k in range(half) if a[k] != a[half + k])} not"))
            continue
        if os.environ.get("HUDS"):
            a = huds(ours(prog, grp, level, skill, peace, play, -4 - 16 * HOW)[1])
            b = huds(theirs(ref, path, level, skill, peace, play, -4))
            if HOW >> 3 not in (0, 2):             # nothing in the bar is over anything else, and it is in another order
                a, b = [sorted(x) for x in a], [sorted(x) for x in b]
            wrong = [t for t in range(min(len(a), len(b))) if a[t] != b[t]]
            same = len(b) - len(wrong)
            good, total = good + same, total + len(b)
            print(f"{called(level)[:-4]}: {same} of {len(b)} screens the same, {sum(map(len, b))} pictures"
                  + "".join(f", {sum(m[4] == n for x in b for m in x)} of {n}" for n in map(int, filter(None, os.environ.get("COUNT", "").split(",")))))
            for t in wrong[:show]:
                u, v = [m for m in a[t] if m not in b[t]], [m for m in b[t] if m not in a[t]]
                print(f"      {t}: {u} not {v}")
            continue
        if os.environ.get("MAP"):
            a = charts(ours(prog, grp, level, skill, peace, play, -8)[1])
            b = charts(theirs(ref, path, level, skill, peace, play, -8))
            wrong = [t for t in b if a.get(t) != b[t]]
            good, total = good + len(b) - len(wrong), total + len(b)
            print(f"{called(level)[:-4]}: {len(b) - len(wrong)} of {len(b)} maps the same, {sum(len(x[0]) for x in b.values())} lines")
            for t in wrong[:show]:
                u, v = a.get(t, ([], [])), b[t]
                print(f"      {t}: {len(u[0])} lines and {len(v[0])}, {u[1]} {v[1]}",
                      [(x, y) for x, y in zip(u[0], v[0]) if x != y][:2])
            continue
        if os.environ.get("EYES"):
            which = -6 - int(os.environ["EYES"])
            a = eyes(ours(prog, grp, level, skill, peace, play, which)[1])
            b = eyes(theirs(ref, path, level, skill, peace, play, which))
            wrong = [t for t in b if a.get(t) != b[t]]
            good, total = good + len(b) - len(wrong), total + len(b)
            print(f"{called(level)[:-4]}: {len(b) - len(wrong)} of {len(b)} seen from the same place, {len(set(b.values()))} places")
            for t in wrong[:show]:
                print(f"      {t}: {a.get(t)} not {b[t]}")
            continue
        if os.environ.get("POSES"):
            a = poses(ours(prog, grp, level, skill, peace, play, -3 - 16 * HOW)[1])
            b = poses(theirs(ref, path, level, skill, peace, play, -3))
            same = sum(a.get(k) == v for k, v in b.items())
            good, total = good + same, total + len(b)
            print(f"{called(level)[:-4]}: {same} of {len(b)} looks the same")
            why = {}
            for k, v in b.items():
                u = a.get(k, ())
                if u != v:
                    f = [("shadow " if n >= 12 else "") + POSE[n % 12] for n in range(min(len(u), len(v))) if u[n] != v[n]]
                    why.setdefault(", ".join(f) or f"{len(u) // 12} drawn not {len(v) // 12}", []).append((k, u, v))
            for f, v in sorted(why.items(), key=lambda q: -len(q[1]))[:show]:
                print(f"      {f}: {len(v)}, as {v[0]}")
            continue
        if os.environ.get("SOUNDS"):
            a = cues(ours(prog, grp, level, skill, peace, play, -2)[1])
            b = cues(theirs(ref, path, level, skill, peace, play, -2))
            wrong = [t for t in range(1, min(len(a), len(b))) if a[t] != b[t]]
            same = len(b) - 1 - len(wrong)
            good, total = good + same, total + len(b) - 1
            print(f"{called(level)[:-4]}: {sum(map(len, b[1:]))} sounds, {same} of {len(b) - 1} ticks the same")
            for t in wrong[:show]:
                print(f"      {t}: {a[t]} not {b[t]}")
            continue
        if os.environ.get("TAPE"):
            a = tapes(ours(prog, grp, level, skill, peace, play, -5)[1], True)
            b = tapes(theirs(ref, path, level, skill, peace, play, -5), False)
            m = min(len(a), len(b))
            heard = [t for t in range(m) if a[t][1] != b[t][1]]
            state = next((t for t in range(m) if any(a[t][0][k] != b[t][0][k] for k in FIELD)), None)
            same = sum(x == y for t in range(m) for x, y in zip(a[t][1], b[t][1]))
            loud = sum(1 for t in range(m) if any(b[t][1]))
            good, total = good + same, total + sum(len(t[1]) for t in b)
            print(f"{called(level)[:-4]}: {same} of {sum(len(t[1]) for t in b)} samples the same, {len(heard)} of {len(b)} "
                  f"ticks not, {loud} with sound in them" + ("" if state is None else f"; the world differs at {state}"))
            for t in heard[:show]:
                k = next((k for k in range(min(len(a[t][1]), len(b[t][1]))) if a[t][1][k] != b[t][1][k]), -1)
                print(f"      {t}: from {k}, {a[t][1][k:k + 8]} not {b[t][1][k:k + 8]}")
            continue
        a = ours(prog, grp, level, skill, peace, play, -1 - 16 * HOW * (HOW == 48))
        b = theirs(ref, path, level, skill, peace, play, -1)
        x, y = list(ints(a[1])), ints(b)
        rows = min(len(x), len(y)) // LINE
        told = [False] * MANY
        for t in range(rows * (MANY > 1)):         # the original tells of a killing only where it is showing
            k, who = t * LINE + 22, t % MANY       # nor then says anything else to them for a while
            told[who] = x[k] != y[k] and (x[k] == -1 or y[k] in (115, 116) or told[who])
            if told[who]:
                x[k] = y[k]
        first = next((t for t in range(rows)
                      if any(x[t * LINE + k] != y[t * LINE + k] for k in FIELD)), rows)
        if MANY > 1:                               # a row for each of them, the first last
            states = len(y) // LINE // MANY
            state = first // MANY
            good, total = good + state, total + states
            if state == states and len(x) == len(y):
                print(f"{called(level)[:-4]}: all {states} the same, {MANY} players, {deaths(y)} killed")
                continue
            state = min(state, rows // MANY - 1)
            print(f"{called(level)[:-4]}: {state} of {states} the same, code {a[0]}, then")
            for r in range(state * MANY, min(rows, state * MANY + MANY)):
                who = MANY - 1 - r % MANY
                why = [f"{(FIELD if not who else MATE).get(k, FIELD[k])} {x[r * LINE + k]} not {y[r * LINE + k]}"
                       for k in FIELD if x[r * LINE + k] != y[r * LINE + k]]
                if why:
                    print(f"      player {who}: " + ", ".join(why[:8]))
            if show:
                explain(ours(prog, grp, level, skill, peace, play, state)[1],
                        theirs(ref, path, level, skill, peace, play, state), show)
            continue
        good, total = good + first, total + len(y) // LINE
        if first == len(y) // LINE:
            print(f"{called(level)[:-4]}: all {first} the same")
            continue
        why = [f"{FIELD[k]} {x[first * LINE + k]} not {y[first * LINE + k]}" for k in FIELD
               if first < rows and x[first * LINE + k] != y[first * LINE + k]]
        print(f"{called(level)[:-4]}: {first} of {len(y) // LINE} the same, code {a[0]}, then "
              + ", ".join(why[:6]))
        if show and first < rows:
            explain(ours(prog, grp, level, skill, peace, play, first)[1],
                    theirs(ref, path, level, skill, peace, play, first), show)
    print(f"{good} of {total} ticks")


if __name__ == "__main__":
    main()
