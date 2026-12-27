"""Duke Nukem 3D: parts of the game, run."""
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile

from common import DUKE, case, deep_stack
import hewc
import hewrun
from hewrun import Interp

deep_stack()          # as it was when these ran after recurse.hew
# A saved game. That all of it comes back is `KEEP=1 worldcheck.py`'s to say;
# here is that nothing has been added to it and left out, that numbers come back,
# and what is not one is not taken for one.
_r = subprocess.run([sys.executable, os.path.join(DUKE, "keep.py"), "--check"], capture_output=True, text=True)
case("duke: a saved game has everything there is in it", _r.returncode == 0, _r.stdout + _r.stderr)
with tempfile.TemporaryDirectory() as _t:
    _p = os.path.join(shutil.copytree(DUKE, os.path.join(_t, "duke")), "keep.hew")
    with open(_p, "a", encoding="utf-8") as _f:
        _f.write("""
fn there_and_back(v: i64) -> i64
    uses { clock.deadline }
{
    let o: list<Byte> = [];
    put(o, v);
    let r = Reader { at: 0, ok: true };
    let n = whole(o, r);
    if r.ok && r.at == len(o) { n } else { 12345 }
}
""")
    _it = Interp(hewc.program(_p)[0], _p)
_bytes = lambda b: [hewrun.Record("Byte", {"b": _k}) for _k in b]
_odd = [0, 1, -1, 63, -64, 64, 2 ** 31 - 1, -2 ** 31, 2 ** 63 - 1, -2 ** 63]
_back = [_it.call("there_and_back", [_n]) for _n in _odd]
case("duke: a number saved is the number loaded", _back == _odd, f"{_back}")
_r = hewrun.Record("Reader", {"at": 0, "ok": True})
_it.call("whole", [_bytes([128, 128]), _r])
case("duke: a number cut short is not one", _r.fields["ok"] is False)
_p = os.path.join(DUKE, "save.hew")
_it = Interp(hewc.program(_p)[0], _p)
_save = lambda mark=b"HEWS", n=3: mark + struct.pack("<6I", 1, 2, 1, 4, 3, n) + b"TOP".ljust(20, b"\0") + bytes(16000)
_said = [_it.call("entry", [_bytes(_b)]) for _b in (_save(), _save(b"HEWT"), _save(n=0), _save(n=20), _save()[:-1])]
case("duke: a saved game says what it is, and what is not one says nothing",
     [_e.fields["there"] for _e in _said] == [True, False, False, False, False]
     and [_c.fields["d"] for _c in _said[0].fields["name"]] == list(b"TOP")
     and [_said[0].fields[_k] for _k in ("episode", "level", "skill")] == [1, 3, 3], f"{_said[0]}")

# What was set comes back as it was, whatever it was, and what is not that is
# what it all is to begin with.
_p = os.path.join(DUKE, "settled.hew")
_it = Interp(hewc.program(_p)[0], _p)
_r = random.Random(7)
_plain = [_k.fields["b"] for _k in _it.call("settled", [_it.call("options", [])])]
_good, _kept = [], []
for _k in range(12):
    _b = list(b"HEWC") + [_r.randrange(2) for _ in range(3)] + [_r.randrange(65), _r.randrange(64), _r.randrange(64)]
    _b += [_r.randrange(2) for _ in range(3)] + [_r.randrange(64), _r.randrange(64)]
    _b += [_r.randrange(2) for _ in range(8)] + [0]
    _n = _r.randrange(20)
    _good.append(_b + [_n] + [_r.randrange(32, 127) for _ in range(_n)] + [0] * (20 - _n))
    _kept.append([_x.fields["b"] for _x in _it.call("settled", [_it.call("settling", [_bytes(_good[-1])])])])
case("duke: what was set comes back", _kept == _good, f"{[i for i in range(12) if _kept[i] != _good[i]]}")
_bad = [_good[0][:-1], _good[0] + [0], [0] + _good[0][1:], []]
case("duke: and what is not that is as it is to begin with",
     all([_x.fields["b"] for _x in _it.call("settled", [_it.call("settling", [_bytes(_b)])])] == _plain for _b in _bad))

# A picture of the screen is a PCX: read here as any program would.
_p = os.path.join(DUKE, "pcx.hew")
_it = Interp(hewc.program(_p)[0], _p)
for _wide, _high in ((7, 5), (130, 3)):
    _dots = [_r.choice((3, 3, 3, 3, 200, _r.randrange(256))) if _k > 100 else 9 for _k in range(_wide * _high)]
    _hues = [_r.randrange(64) for _ in range(768)]
    _b = [_k.fields["b"] for _k in _it.call("pictured", [_bytes(_dots), _wide, _high, _bytes([1] + _hues), 1])]
    _lx, _ly, _hx, _hy = struct.unpack_from("<4H", bytes(_b), 4)
    _row, _at, _got = struct.unpack_from("<H", bytes(_b), 66)[0], 128, []
    while len(_got) < _row * _high:
        _n = 1
        if _b[_at] >= 192:
            _n, _at = _b[_at] - 192, _at + 1
        _got += [_b[_at]] * _n
        _at += 1
    case(f"duke: a picture of the screen {_wide} wide is one others can read",
         _b[:4] == [10, 5, 1, 8] and (_lx, _ly, _hx, _hy) == (0, 0, _wide - 1, _high - 1) and _row == _wide + _wide % 2
         and [_got[_y * _row + _x] for _y in range(_high) for _x in range(_wide)] == _dots
         and _b[_at:] == [12] + [_k * 4 for _k in _hues], f"{len(_b)} {_at}")

# Maps of somebody's own come in an archive of their own, and are known by name.
_p = os.path.join(DUKE, "board.hew")
_it = Interp(hewc.program(_p)[0], _p)
_arc = b"KenSilverman" + struct.pack("<I", 2) + b"ONE.MAP".ljust(12, b"\0") + struct.pack("<I", 3) + b"LONGNAME.MAP" + struct.pack("<I", 5) + b"abcdefgh"
_all = _bytes(b"??" + _arc + b"?")
_name = lambda b: [hewrun.Record("Digit", {"d": _k}) for _k in b]
_bs = _it.call("boards", [_all, 2, len(_arc)])
_got = [(bytes(_d.fields["d"] for _d in _b.fields["name"]), _b.fields["at"], _b.fields["size"]) for _b in _bs]
case("duke: maps of somebody's own are found, and where", _got == [(b"ONE.MAP", 50, 3), (b"LONGNAME.MAP", 53, 5)], f"{_got}")
_got = [_it.call("board_called", [_bs, _name(_n)]) for _n in (b"LONGNAME.MAP", b"ONE.MAP", b"ONE.MA", b"")]
case("duke: and by their names, or not at all", _got == [1, 0, 90, 90], f"{_got}")
case("duke: and there are none in what is not an archive", _it.call("boards", [_all, 3, len(_arc) - 1]) == [])

# The lock: what it hides, and that what it hid comes back.
_p = os.path.join(DUKE, "lock.hew")
_it = Interp(hewc.program(_p)[0], _p)
_pic = lambda n: _it.call(n, [])
_fem = [_pic("FEMPIC1"), _pic("FEMPIC2"), _pic("FEMPIC3")]
_shut = [_it.call("in_place_of", [_k, 0, True]) for _k in _fem + [77]]
case("duke: the lock covers a wall and nothing else",
     _shut == [_pic("BLANKSCREEN"), _pic("SCREENBREAK6"), _pic("SCREENBREAK6"), 77], f"{_shut}")
_open = [_it.call("in_place_of", [_k, _w, False]) for _k, _w in zip(_shut, _fem + [0])]
case("duke: and gives it back", _open == _fem + [77], f"{_open}")

_p = os.path.join(DUKE, "dials.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = [_it.call("brighter", [_k, _less]) for _k, _less in ((0, False), (28, False), (0, True), (28, True))]
case("duke: it gets brighter by steps, and round again", _got == [4, 0, 28, 24], f"{_got}")

# What covers a window however the picture in it is rolled, and a picture
# turned into a tile. How it looks is `framecheck.py`'s to say.
_p = os.path.join(DUKE, "monitor.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = _it.call("on_end", [[hewrun.Record("Byte", {"b": _k}) for _k in range(6)], 3, 2])
case("duke: rows are stood on end", [d.fields["b"] for d in _got] == [0, 3, 1, 4, 2, 5], f"{_got}")
case("duke: a leaning picture covers the window",
     [_it.call("covers", [320, 200, _c, _s]) for _c, _s in ((16384, 0), (0, 16384), (11585, 11585))] == [324, 204, 370],
     f"{[_it.call('covers', [320, 200, _c, _s]) for _c, _s in ((16384, 0), (0, 16384), (11585, 11585))]}")

# A font is kept only as far as the songs go. What a note plays is moved to
# where that is, and one that is not all there is not played.
_p = os.path.join(DUKE, "thrift.hew")
_it = Interp(hewc.program(_p)[0], _p)
_rec = hewrun.Record
_bs = [_rec("Block", {"on": _k in (2, 3, 6), "at": 0}) for _k in range(8)]
_it.call("numbered", [_bs])
_sf = _it.call("no_sf2", [])
_shape = _rec("Shape", dict(delay=0, attack=1, hold=0, decay=1, release=1))
_whole = {_k: 0 for _k in ("cents", "atten", "pan", "drop", "sag", "resonance", "bend_env", "open_env", "bend_lfo",
                           "open_lfo", "loud_lfo", "lfo", "vibrato", "vib", "lfo_after", "vib_after", "group")}


def _placed(a, b, c, d):
    _pt = _rec("Patch", dict(_whole, start=a, lstart=b, lend=c, stop=d, loops=True, until=False, rate=44100,
                             cutoff=13500, amp=_shape, shape=_shape))
    _r = _it.call("placed", [_sf, _pt])
    return [list(_r.payload.values())[0].fields[_k] for _k in ("start", "lstart", "lend", "stop")] if _r.payload else None


_got = [_placed(2100, 2200, 4000, 4096)]
_sf.fields["blocks"] = _bs
_got += [_placed(*_a) for _a in ((2100, 2200, 4000, 4096), (6144, 6200, 6300, 7168), (2100, 2200, 4000, 4097),
                                 (3000, 3100, 6200, 6300), (0, 1, 2, 3), (7000, 7100, 9000, 9001))]
case("duke: a sample is looked for where it was kept, and not played if it was not",
     _got == [[2100, 2200, 4000, 4096], [52, 152, 1952, 2048], [2048, 2104, 2204, 3072], None, None, None, None], f"{_got}")

# A drum is hit, an instrument is chosen, and a note of it is played twice and let
# go. The song is gone through twice as well, so each is met more than once.
_track = bytes((0, 0x99, 38, 90, 0, 0xC0, 5, 0, 0x90, 60, 100, 0, 60, 100, 0, 60, 0, 0, 0xFF, 0x2F, 0))
_song = b"MThd" + struct.pack(">I3H", 6, 0, 1, 96) + b"MTrk" + struct.pack(">I", len(_track)) + _track
_xs = [_rec("Byte", {"b": _b}) for _b in b"KenSilverman" + struct.pack("<I12sI", 1, b"A.MID", len(_song)) + _song]
_ns = _it.call("every_song", [_xs, _it.call("grp_open", [_xs])])
_got = sorted(tuple(_k.fields[_f] for _f in ("bank", "prog", "key", "vel")) for _k in _ns.keys())
case("duke: which notes the songs play, each once", _got == [(0, 5, 60, 100), (128, 0, 38, 90)], f"{_got}")

sys.path.insert(0, DUKE)
import duke as _duke                                                 # noqa: E402
_chunk = lambda n, b: struct.pack("<4sI", n, len(b)) + b + bytes(len(b) % 2)
_list = lambda n, b: _chunk(b"LIST", n + b)
_pdta, _smpl = _list(b"pdta", _chunk(b"phdr", bytes(76))), bytes(range(100))
_font = _chunk(b"RIFF", b"sfbk" + _list(b"INFO", _chunk(b"INAM", b"odd")) + _list(b"sdta", _chunk(b"smpl", _smpl)) + _pdta)
with tempfile.TemporaryDirectory() as _t:
    _p = os.path.join(_t, "a.sf2")
    with open(_p, "wb") as _f:
        _f.write(_font)
    _head, _at, _size = _duke.tables(_p)
    case("duke.py: a font is its tables, and where its samples are",
         _font[_at:_at + _size] == _smpl and _pdta in _head and _smpl not in _head
         and struct.unpack_from("<I", _head, 4)[0] == len(_head) - 8, f"{_at} {_size} {_head}")
    with open(_p, "wb") as _f:
        _f.write(b"RIFF and nothing else of the kind")
    case("duke.py: what is not a font is none", _duke.tables(_p) == (b"", 0, 0), f"{_duke.tables(_p)}")
_grp = b"KenSilverman" + struct.pack("<I12sI12sI", 2, b"A.ART", 5, b"B.MID", 6) + b"12345MThd.."[:11]
case("duke.py: the songs are sent by themselves",
     _duke.songs(_grp) == b"KenSilverman" + struct.pack("<I12sI", 1, b"B.MID", 6) + b"MThd..", f"{_duke.songs(_grp)}")
sys.path.remove(DUKE)

# A room's outline in triangles. Every one must turn as the room does, and
# between them come to its area: then they cover it, and nothing twice.
_p = os.path.join(DUKE, "cut.hew")
_it = Interp(hewc.program(_p)[0], _p)


def _cut(*rings):
    _w = []
    for _ring in rings:
        _at = len(_w)
        _w += [(x, y, _at + (k + 1) % len(_ring)) for k, (x, y) in enumerate(_ring)]
    return _cut_walls(_w)


def _cut_walls(_w):
    _m = hewrun.Record("Map", dict(
        sectors=[hewrun.Record("Sector", dict(wall=0, walls=len(_w)))],
        walls=[hewrun.Record("Wall", dict(x=x, y=y, point2=p)) for x, y, p in _w]))
    _of = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return [_of(*(_w[t.fields[k]] for k in "abc")) for t in _it.call("cut", [_m, 0])]


_square = [(0, 0), (900, 0), (900, 900), (0, 900)]
_pillar = lambda x, y: [(x, y), (x, y + 100), (x + 100, y + 100), (x + 100, y)]
for _what, _rings, _area in (
        ("a square", [_square], 1620000),
        ("a room with a corner in it", [[(0, 0), (900, 0), (100, 100), (0, 900)]], 180000),
        ("a room round a pillar", [_square, _pillar(400, 400)], 1600000),
        ("a room round two pillars", [_square, _pillar(200, 400), _pillar(600, 500)], 1580000),
        ("a shut door, that doubles back", [[(0, 0), (0, 576), (0, 30), (-64, 0), (-128, 30), (-128, 576), (-128, 0)]], 3840)):
    _got = _cut(*_rings)
    case(f"duke: {_what} is cut into triangles",
         abs(sum(_got)) == _area and (min(_got) >= 0 or max(_got) <= 0), f"{_got}")
for _what, _got in (("a room that crosses itself", _cut([(0, 0), (900, 900), (900, 0), (0, 900)])),
                    ("a room with a pillar outside it", _cut(_square, [(5, -200), (5, -100), (100, -100)])),
                    ("a room with no end", _cut_walls([(0, 0, 1), (900, 0, 2), (900, 900, 1)])),
                    ("a room whose walls are another's", _cut_walls([(0, 0, 1), (900, 0, 2), (900, 900, 7)]))):
    case(f"duke: {_what} is not cut wrongly", _got == [], f"{_got}")

# What is in a mirror is seen from as far behind it. Whether it is what the
# original shows is `framecheck.py`'s to say.
_p = os.path.join(DUKE, "mirror.hew")
_it = Interp(hewc.program(_p)[0], _p)
_rec = hewrun.Record
_e = _rec("Eye", dict(x=0, y=0, z=0, sector=0, angle=0, cos=16384, sin=0, width=640, height=400, horizon=200,
                      across=640, down=400, lean=0))
_v = _it.call("turned_round", [_e, _rec("Pane", dict(wall=0, sector=3, lo=100, hi=200))])
case("duke: a mirror's columns come the other way round",
     [_v.fields[_k] for _k in ("sector", "lo", "hi")] == [3, 439, 541], f"{_v}")
_corner = lambda x, y, u: _rec("Corner", dict(a0=x, a1=y, a2=0, a3=u, b0=0, b1=7, b2=0, b3=0, c0=0, c1=0, c2=0, c3=0,
                                              d0=0, d1=0, d2=0, d3=0))
_end = lambda x, y, u, d: _rec("End", {"c": _corner(x, y, u), "off": d})
_c = _it.call("cut", [_end(0, 0, 0, 30), _end(400, -80, 2048, -10)])
case("duke: what crosses the glass is cut where it does",
     [_c.fields[_k] for _k in ("a0", "a1", "a3", "b1")] == [300, -60, 1536, 7], f"{_c}")

# Rooms one over the other. What they look like is `framecheck.py`'s again.
_p = os.path.join(DUKE, "stack.hew")
_it = Interp(hewc.program(_p)[0], _p)
case("duke: a floor out of the way is past the eye by whole steps, and a ceiling too",
     [_it.call("past", _a) for _a in ([20480, 10240, False], [0, 100000, False], [0, 10240, True], [90000, 10240, True])]
     == [53248, 131072, -32768, -8304], str([_it.call("past", [90000, 10240, True])]))
_seen = lambda x, y: _rec("Seen", dict(across=x * 16384, ahead=y * 16384))
case("duke: how far a wall is where it is looked at",
     [_it.call("away", [_e, _seen(-1000, 1000), _seen(1000, 3000), _c]) for _c in (0, 320, 640)] == [16000, 32000, 4194304],
     str([_it.call("away", [_e, _seen(-1000, 1000), _seen(1000, 3000), _c]) for _c in (0, 320, 640)]))
case("duke: a floor out of sight below the picture does not count",
     [_it.call("edge_shows", [_e, _seen(-1000, 1000), _seen(1000, 1000), 320, _z]) for _z in (12000, 13000, -12000, -13000)]
     == [True, False, True, False])

# What the later edition changed. Whether it plays the same is `worldcheck.py`'s
# to say. Its scripts have four more settings among the 26, and are known by it.
_p = os.path.join(DUKE, "level.hew")
_it = Interp(hewc.program(_p)[0], _p)
_first = list(range(100, 126))
_later = _first[:7] + [211] + _first[7:23] + [37] + _first[23:] + [9, 2]
for _label, _has, _want in (("the first edition's", _first, _first + [176, 0, 64, 0]),
                            ("the later one's", _later, _first + [211, 37, 9, 2])):
    _got = [d.fields["n"] for d in _it.call("settled", [[hewrun.Record("Cell", {"n": _n}) for _n in _has]])]
    case(f"duke: {_label} settings are each in their place", _got == _want, f"{_got}")
_p = os.path.join(DUKE, "menu.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = [[_it.call("goes_to", [100, _k, _last, _own]) for _k in (30, 31, 32, 33, 34, 24)]
        for _last, _own in ((3, False), (4, False), (4, True), (5, True))]
case("duke: the later edition has a fourth episode to choose, and there may be maps after it",
     _got == [[0, 1, 2, 10, 10, 10], [0, 1, 2, 3, 10, 10], [0, 1, 2, 10, 10, 3], [0, 1, 2, 3, 10, 4]], f"{_got}")
_p = os.path.join(DUKE, "front.hew")
_it = Interp(hewc.program(_p)[0], _p)
_fade = _it.call("FADE", [])
_got = [[_it.call("bangs", [_fade + _k, _new]) for _k in (120, 121, 221, 279, 280, 395)] for _new in (False, True)]
case("duke: and more to its title", _got == [[0, 1, 2, 2, 2, 2], [0, 1, 2, 2, 3, 4]], f"{_got}")

# How a level was done: to the second, and never by the hour. What it looks
# like is `tallycheck.py`'s to say, which needs the original.
_p = os.path.join(DUKE, "tally.hew")
_it = Interp(hewc.program(_p)[0], _p)
for _n, _want in ((0, "00:00"), (25, "00:00"), (26, "00:01"), (1559, "00:59"), (1560, "01:00"),
                  (1560 * 61 + 26 * 5, "01:05"), (2147483647, None)):
    _said = "".join(chr(d.fields["d"]) for d in _it.call("timed", [_n]))
    case(f"duke: {_n} ticks are {_want or 'something'}", _said == _want or _want is None and len(_said) == 5, _said)
case("duke: and the sums come up a part at a time",
     [_it.call("rung", [t]) for t in (0, 180, 181, 240, 241, 361, 421, 541, 601, 99999)] == [0, 0, 1, 1, 2, 3, 4, 5, 6, 6])

# What only the whole game's maps have moving in them. Whether it moves as the
# original's does is `MACHINES=17,26 worldcheck.py`'s to say.
_p = os.path.join(DUKE, "works.hew")
_it = Interp(hewc.program(_p)[0], _p)
_side = lambda pic, stat, back: _rec("Wall", dict(dict.fromkeys(
    "x y point2 next_sector pic shade pal x_repeat y_repeat x_pan y_pan lotag hitag extra".split(), 0),
    next_wall=back, stat=stat, over_pic=pic))
_m = _rec("Map", {"sectors": [_rec("Sector", dict(dict.fromkeys(
    "ceil_z floor_z ceil_stat floor_stat ceil_pic ceil_slope ceil_shade ceil_pal ceil_x ceil_y floor_pic floor_slope "
    "floor_shade floor_pal floor_x floor_y visibility lotag hitag extra".split(), 0), wall=0, walls=3))],
    "walls": [_side(230, 85, 3), _side(230, 255, 4294967295), _side(7, 85, 4), _side(230, 85, 0), _side(7, 85, 2)]})
_it.call("no_force", [_m, 0])
case("duke: a shield that is down is down from both sides, and nothing else is",
     [(_w.fields["over_pic"], _w.fields["stat"]) for _w in _m.fields["walls"]]
     == [(0, 4), (0, 174), (7, 85), (0, 4), (7, 85)], f"{[_w.fields for _w in _m.fields['walls']]}")
case("duke: which way is which", [_it.call("sign", [_k]) for _k in (-9, 0, 9)] == [-1, 0, 1])

# A body in a door that has shut on it is not seen through the door.
_p = os.path.join(DUKE, "props.hew")
_it = Interp(hewc.program(_p)[0], _p)
_room = lambda ceil, floor, a, b: _rec("Sector", dict(dict.fromkeys(
    "wall walls ceil_pic ceil_slope ceil_shade ceil_pal ceil_x ceil_y floor_pic floor_slope floor_shade floor_pal "
    "floor_x floor_y visibility lotag hitag extra".split(), 0), ceil_z=ceil, floor_z=floor, ceil_stat=a, floor_stat=b))
case("duke: nothing is seen in a place that is shut, but one that slopes may be open",
     [_it.call("crushed", [_room(*_q)]) for _q in ((0, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), (9, 0, 1, 1))]
     == [True, False, False, False, True])

# Whose voice is one's own, and whose is not heard at all.
_p = os.path.join(DUKE, "ears.hew")
_it = Interp(hewc.program(_p)[0], _p)
_body = lambda pic, who: _rec("Sprite", dict(dict.fromkeys(
    "x y z stat shade pal clip x_repeat y_repeat x_off y_off sector status angle owner x_vel z_vel lotag hitag extra".split(), 0),
    pic=pic, y_vel=who))
_o = _rec("Things", {"ss": [_body(1405, 0), _body(1405, 1), _body(1680, 1)] + [_body(0, 0)] * 4093, "sects": None, "stats": None})
_ear = lambda who, rivals: _rec("Listener", dict(x=0, y=0, z=0, sector=0, angle=0, leaving=0, who=who, rivals=rivals))
case("duke: whoever is looked through is who one is",
     [[_it.call("the_player", [_o, _ear(_w, False), _k]) for _k in (0, 1, 2, 4294967295)] for _w in (0, 1)]
     == [[True, False, False, False], [False, True, False, False]])
case("duke: what the others say is only heard on the same side",
     [[_it.call("a_rival", [_o, _ear(0, _r), _k]) for _k in (0, 1, 2, 4294967295)] for _r in (False, True)]
     == [[False] * 4, [False, True, False, False]])

# The later edition's rules have words the shareware's never use, and a word
# that nothing does ends whatever says it. What reads them and what does them
# have to agree on how many numbers follow.
_c = os.path.join(DUKE, "con.hew")
_a = os.path.join(DUKE, "act.hew")
_con, _act = Interp(hewc.program(_c)[0], _c), Interp(hewc.program(_a)[0], _a)
_odd = [_k for _k in range(112) if _k not in (7, 14, 24, 32, 51, 64, 67, 68, 81)     # which are read some other way, or by nobody
        and (_con.call("asks", [_k]) != _act.call("asked", [_k]) if _con.call("conditional", [_k])
             else _con.call("operands", [_k]) != _act.call("given_to", [_k]))]
case("duke: a word of the rules is read as it is done", _odd == [], f"{_odd}")
_nul = _rec("Name", dict(a=0, b=0, c=0, n=0))
_numbers = lambda n, v=0: [_rec("Cell", {"n": v}) for _ in range(n)]
_foes = []
for _word in (b"1 1975 ", b"2 1975 ", b"0 1975 "):
    _got = _rec("Con", dict(at=0, end=len(_word) + 7, ptr=1, code=_numbers(1, 98), labels=[], keys=_con.call("KEYS", []),
                            actors=_numbers(6144, -1), foes=_numbers(6144), quotes=[_nul] * 128, noises=[_nul] * 450, stages=[_nul] * 44,
                            volumes=[_nul] * 4, skills=[_nul] * 5, songs=[_nul] * 44, theme=_nul, limits=[], actor=-1, state=False,
                            ifs=0, open=0, fault=0, whence=0))
    _con.call("ruled", [[_rec("Byte", {"b": _b}) for _b in _word + b"5 enda "], _got, True])
    _foes.append([(_i, _x.fields["n"]) for _i, _x in enumerate(_got.fields["foes"]) if _x.fields["n"]] + [_got.fields["fault"]])
case("duke: the rules can make a monster of what the game has none for", _foes == [[(1975, 1), 0], [(1975, 2), 0], [0]], f"{_foes}")

# Several players. Whether those nobody is playing do as the original's is
# `BOTS=1 worldcheck.py`'s to say, and how the table looks `tallycheck.py`'s.
_p = os.path.join(DUKE, "bots.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = [[_it.call("reaches", [_k, _e]) for _e in range(12)] for _k in (0, 1, 2, 4, 5, 7, 11)]
case("duke: how far off somebody fights depends on what both of them hold",
     _got == [[128] * 12, [1024] * 4 + [2560, 128, 2560, 2560, 1024] + [2560] * 3,
              [512] * 4 + [2560, 128, 2560, 2560, 1024] + [2560] * 3, [2560] * 12,
              [512] * 4 + [2048, 512, 2560, 2560, 512] + [2560] * 3, [1536] * 4 + [2560] + [1536] * 7,
              [128] * 4 + [2560, 128, 2560, 2560] + [128] * 4], f"{_got}")
_p = os.path.join(DUKE, "talk.hew")
_it = Interp(hewc.program(_p)[0], _p)
_line = lambda n, left: _rec("Line", {"cs": [_rec("Digit", {"d": n})], "left": left})
_talk = lambda *ls: _rec("Talk", {"lines": list(ls), "bot": 155, "mode": 0, "typed": [], "hoarse": 0})
_t = _talk(*[_line(_k, 9 - _k) for _k in range(4)])
_it.call("utter", [_t, [_rec("Digit", {"d": 77})]])
case("duke: four things said are kept, and the oldest goes",
     [_l.fields["cs"][0].fields["d"] for _l in _t.fields["lines"]] == [77, 0, 1, 2], f"{_t}")
_t = _talk()
_it.call("speaks", [_t])
_says = lambda keys, n: [_it.call("told_to", [_t, _k, _c, n]) for _k, _c in keys]
_got = _says([(11, 104), (12, 105), (30, 33), (42, 8), (40, 13)], 4)
case("duke: what is typed is in capitals, and one can go back",
     _got == [9] * 5 and [_d.fields["d"] for _d in _t.fields["typed"]] == [72, 73] and _t.fields["mode"] == 2, f"{_got} {_t}")
_got = []
for _k, _c in ((40, 13), (4, 97), (31, 50), (38, 57), (39, 48), (44, 32), (41, 27)):
    _t.fields["mode"] = 2
    _got.append((_it.call("told_to", [_t, _k, _c, 4]), _t.fields["mode"]))
case("duke: and is for all, for one, or for nobody after all",
     _got == [(8, 0), (8, 0), (1, 0), (8, 0), (9, 2), (9, 0), (9, 0)], f"{_got}")
_t.fields["mode"] = 1
case("duke: with two playing nobody is asked", _says([(40, 13)], 2) == [8] and _t.fields["mode"] == 0)
_p = os.path.join(DUKE, "contest.hew")
_it = Interp(hewc.program(_p)[0], _p)


def _round(line, full, atomic, c, *fields):
    out = []
    for _ in range(12):
        c = _it.call("changed", [c, line, full, atomic])
        out.append(tuple(c.fields[f] for f in fields))
    return out


_c = _it.call("contest", [])
_got = [_round(0, False, False, _c, "kind")[:4], _round(1, False, False, _c, "episode")[:2], _round(1, True, True, _c, "episode")[:5],
        _round(2, False, False, _c, "level")[4:7], _round(2, True, False, _c, "level")[5:8],
        _round(3, False, False, _c, "monsters", "skill")[:6]]
case("duke: a game for several is chosen a line at a time, and round again",
     _got == [[(1,), (2,), (0,), (1,)], [(0,), (0,)], [(1,), (2,), (3,), (0,), (1,)], [(5,), (0,), (1,)], [(6,), (0,), (1,)],
              [(True, 0), (True, 1), (True, 2), (True, 3), (False, 0), (True, 0)]], f"{_got}")
case("duke: hurting friends is only for those who have some",
     _round(5, False, False, _c, "friendly")[:2] == [(True,), (True,)])
_p = os.path.join(DUKE, "shouts.hew")
_it = Interp(hewc.program(_p)[0], _p)
_wad = b"IWAD" + struct.pack("<2I", 4, 17) + b"abcde" + struct.pack("<2I8s", 0, 0, b"") + b"".join(
    struct.pack("<2I8s", _a, _n, b"") for _a, _n in ((12, 3), (15, 2), (15, 900)))
_file = lambda fs: [(_f.fields["at"], _f.fields["size"]) for _f in fs]
_xs = [_rec("Byte", {"b": _k}) for _k in b"zz" + _wad]
_got = _file(_it.call("shouts", [_xs, 2, len(_wad), []]))
case("duke: what can be shouted is found, but for its first and what is not there",
     _got == [(14, 3), (17, 2)] + [(0, 0)] * 8, f"{_got}")
_xs[2] = _rec("Byte", {"b": 0})
case("duke: and nothing is, in what is not such a file", _file(_it.call("shouts", [_xs, 2, len(_wad), []])) == [(0, 0)] * 10)


_p = os.path.join(DUKE, "totals.hew")
_it = Interp(hewc.program(_p)[0], _p)
_row = lambda ts, slips: _rec("Row", {"name": [], "pal": 9, "tally": [_rec("Score", {"n": _n}) for _n in ts + [0] * 5], "slips": slips})
_rows = [_row([0, 5, 2], 1), _row([3, 0, 0], 0), _row([0, 0, 0], 4)]
case("duke: killing oneself is taken from those one has killed",
     [_it.call("earned", [_rows, _k]) for _k in range(3)] == [6, 3, -4], f"{[_it.call('earned', [_rows, _k]) for _k in range(3)]}")
case("duke: and is a death like another", [_it.call("died", [_rows, _k]) for _k in range(3)] == [4, 5, 6])
