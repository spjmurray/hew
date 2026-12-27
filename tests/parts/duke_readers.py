"""Duke Nukem 3D: the asset readers and the synthesiser."""
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile

from common import ROOT, case, compiled, deep_stack
import hewast
import hewc
import hewvc

deep_stack()          # as it was when these ran after recurse.hew
# The Duke Nukem 3D asset readers. No game data is in this repository, so
# the archive is made here, one of each thing; ref.py reads it with none of
# the same code, and the two have to print the same.
DUKE = os.path.join(ROOT, "examples", "duke")
REPORT = os.path.join(DUKE, "report.hew")


def _grp(files):
    return (b"KenSilverman" + struct.pack("<I", len(files))
            + b"".join(struct.pack("<12sI", n, len(b)) for n, b in files)
            + b"".join(b for _, b in files))


def _level(point2=0, wall_x=-512, walls=3, sector=0, start=0, version=7,
           around=3):
    """One triangle, with a sprite where E1L6 has one: off the map."""
    return (struct.pack("<iiiihH", version, 64, -64, -8192, 512, start)
            + struct.pack("<H", 1)
            + struct.pack("<HHiiHHHhb3BHhb3BBxhhh", 0, around, -9000, 9000, 1, 64,
                          89, -300, -5, 1, 2, 3, 181, 300, 7, 4, 5, 6, 239,
                          -1, 32767, -1)
            + struct.pack("<H", walls)
            + b"".join(struct.pack("<iiHhhHHHb5Bhhh", x, y, p, -1, -1, 1, 2, 3,
                                   -1, 5, 6, 7, 8, 9, -2, 10, -1)
                       for x, y, p in ((wall_x, 0, 1), (512, 0, 2),
                                       (0, 131072, point2)))
            + struct.pack("<H", 1)
            + struct.pack("<iiiHHbBBxBBbbH6hhhh", 536868862, -7, 8, 32768, 1405,
                          -3, 4, 32, 40, 41, -1, 1, sector, 0, 2047, -1, 1, 2,
                          -3, 4, 5, -1))


def _tiles(last=2, w=(3, 0, 2)):
    return (struct.pack("<4i", 1, 2816, 0, last)
            + struct.pack("<3h3h3I", *w, 5, 9, 4, 0, 1, 0x80000001)
            + bytes(range(100, 123)))


_colours = (bytes(i % 64 for i in range(768)) + struct.pack("<H", 2)
            + bytes(range(256)) * 2 + bytes(65536))
_whole = [(b"E1L1.MAP", _level()), (b"TILES000.ART", _tiles()),
          (b"PALETTE.DAT", _colours), (b"A.MID", b"MThd"), (b"NONE.VOC", b"")]
with tempfile.TemporaryDirectory() as _t:
    _rd, _rc = hewc.program(REPORT)
    _obs = hewvc.verify(_rc)
    _bad = [(o.owner, o.kind, o.result.kind) for o in _obs
            if o.result.kind != "PROVED"]
    case("duke: every obligation is proved", not _bad, f"{_bad}")
    case("duke: and there are enough of them", len(_obs) >= 700,
         f"{len(_obs)} obligations")
    _spent = sum(max(o.result.cost, 0) for o in _obs)
    case("duke: and cheaply", _spent < 6_000_000, f"{_spent} steps")
    _b, _g = os.path.join(_t, "report"), os.path.join(_t, "x.grp")
    compiled(_rd, _rc, REPORT, "main", _b)

    def _report(blob):
        r = subprocess.run([_b], input=blob, capture_output=True)
        return r.returncode, r.stdout.decode()
    with open(_g, "wb") as _f:
        _f.write(_grp(_whole))
    _want = subprocess.run([sys.executable, os.path.join(DUKE, "ref.py"), _g],
                           capture_output=True, text=True).stdout
    _got = _report(_grp(_whole))
    case("duke: a report is what the reference reads",
         _got == (0, _want) and _want.count("\n") == 271, f"{_got[0]}")

    # Files that lie, each about one thing.
    # The Atomic Edition's E4L1 has three of these, and E3L4 one.
    _two = _grp([(b"M.MAP", _level(around=2))])
    with open(_g, "wb") as _f:
        _f.write(_two)
    _want = subprocess.run([sys.executable, os.path.join(DUKE, "ref.py"), _g],
                           capture_output=True, text=True).stdout
    case("duke: a sector may have two walls and no room between them",
         _report(_two) == (0, _want) and "S 0 0 0 2 " in _want,
         f"{_report(_two)}")
    _all = _grp(_whole)
    for _label, _blob, _says in [
            ("not a GRP", b"PWAD" + _all[4:], (1, "")),
            ("cut short", _all[:-1], (1, "")),
            ("more files than it holds",
             _all[:12] + b"\xff\xff\xff\xff" + _all[16:], (1, "")),
            ("a size that wraps",
             _all[:28] + b"\xf0\xff\xff\xff" + _all[32:], (1, ""))]:
        case(f"duke: refused, {_label}", _report(_blob) == _says,
             f"{_report(_blob)[0]}")
    for _label, _name, _body, _says in [
            ("a version it does not know", b"M.MAP", _level(version=6), "E 0 2 6"),
            ("more walls than there are", b"M.MAP", _level(walls=4), "E 0 3 0"),
            ("more walls than the engine holds", b"M.MAP", _level(walls=8193),
             "E 0 3 0"),
            ("a start in no sector", b"M.MAP", _level(start=1), "E 0 4 1"),
            ("a sector with one wall", b"M.MAP", _level(around=1), "E 0 5 0"),
            ("a wall leading nowhere", b"M.MAP", _level(point2=3), "E 0 6 2"),
            ("a wall off the grid", b"M.MAP", _level(wall_x=-131073), "E 0 6 0"),
            ("a sprite in no sector", b"M.MAP", _level(sector=1), "E 0 7 0"),
            ("a tile past the end", b"T.ART", _tiles(w=(3, 1, 2)), "X 0"),
            ("a negative width", b"T.ART", _tiles(w=(3, -1, 2)), "X 0"),
            ("more tiles than the engine holds", b"T.ART", _tiles(last=6144),
             "X 0"),
            ("a palette cut short", b"PALETTE.DAT", _colours[:-1], "X 0")]:
        _got = _report(_grp([(_name, _body)]))
        case(f"duke: refused, {_label}",
             _got[0] == 2 and _says in _got[1].splitlines(), f"{_got}")

    # Without its check the read is refuted, not merely untested.
    for _file, _old, _new, _fn in [
            ("grp.hew", "size > len(xs) - at", "size > len(xs)", "entries"),
            ("art.hew", "t.size > stop - p", "t.size > stop", "tiles"),
            ("map.hew", "go = wall_ok(v, sectors, n)", "go = true", "walls")]:
        _dir = os.path.join(_t, _fn)
        shutil.copytree(DUKE, _dir)
        _src = open(os.path.join(_dir, _file), encoding="utf-8").read()
        with open(os.path.join(_dir, _file), "w", encoding="utf-8") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = {o.result.kind for o in hewvc.verify(
            hewc.program(os.path.join(_dir, _file))[1], {_fn})}
        case(f"duke: `{_fn}` without its check is refuted",
             _src.count(_old) == 1 and "REFUTED" in _kinds, f"{_kinds}")

# The live synthesiser. FluidSynth and scipy are what it is really held
# against, by synthcheck.py, songcheck.py, dspcheck.py and stripcheck.py,
# which need both and a font; here a font of one square wave, recorded in
# stereo, says whether what those found is still so.
def _chunk(tag, b):
    return tag + struct.pack("<I", len(b)) + b + b"\0" * (len(b) % 2)


def _font(mods=b"", gens=b""):
    n = 100                                     # 441 Hz, right half as loud
    wave = [v * k for k in (2, 1) for v in ([4000] * 50 + [-4000] * 50) * 3 + [0] * 46]
    zone = struct.pack("<Hh", 54, 1) + gens
    shdr = b"".join(struct.pack("<20s5IBbHH", b"s", k * 346, k * 346 + 300,
                                k * 346 + n, k * 346 + 2 * n, 44100, 60, 0, 0, 1)
                    for k in (0, 1, 2))
    igen = b"".join(zone + struct.pack("<HhHh", 17, p, 53, k)
                    for k, p in ((0, -500), (1, 500)))
    each = len(igen) // 8
    pdta = b"".join([
        _chunk(b"phdr", b"".join(struct.pack("<20s3H3I", b"p", 0, 0, z, 0, 0, 0)
                                 for z in (0, 1))),
        _chunk(b"pbag", struct.pack("<4H", 0, 0, 1, 0)),
        _chunk(b"pmod", b"\0" * 10),
        _chunk(b"pgen", struct.pack("<HhHh", 41, 0, 0, 0)),
        _chunk(b"inst", b"".join(struct.pack("<20sH", b"i", z) for z in (0, 2))),
        _chunk(b"ibag", struct.pack("<6H", 0, 0, each, len(mods) // 10,
                                    2 * each, 2 * len(mods) // 10)),
        _chunk(b"imod", mods * 2 + b"\0" * 10),
        _chunk(b"igen", igen + b"\0" * 4), _chunk(b"shdr", shdr)])
    return _chunk(b"RIFF", b"sfbk" + _chunk(b"LIST", b"sdta" + _chunk(
        b"smpl", struct.pack(f"<{len(wave)}h", *wave)))
        + _chunk(b"LIST", b"pdta" + pdta))


def _song(*events):
    """(ticks, bytes); 480 ticks are half a second."""
    e = b"".join(bytes([t >> 7 | 128, t & 127]) + b for t, b in events)
    e += b"\0\xff\x2f\0"
    return (b"MThd" + struct.pack(">IHHH", 6, 0, 1, 480) + b"MTrk"
            + struct.pack(">I", len(e)) + e)


with tempfile.TemporaryDirectory() as _t:
    _mp = os.path.join(DUKE, "music.hew")
    _md, _mc = hewc.program(_mp)
    _obs = hewvc.verify(_mc)
    _bad = [(o.owner, o.kind, o.result.kind) for o in _obs
            if o.result.kind != "PROVED"]
    case("duke: every obligation of the player is proved", not _bad, f"{_bad}")
    case("duke: and there are enough of those", len(_obs) >= 4000,
         f"{len(_obs)} obligations")
    _spent = sum(max(o.result.cost, 0) for o in _obs)
    case("duke: and cheaply too", _spent < 40_000_000, f"{_spent} steps")
    _x = os.path.join(DUKE, "dry.hew")
    _dd, _dc = hewc.program(_x)
    _bad = [o.owner for o in hewvc.verify(_dc, {
        d.name for d in hewast.parse(open(_x, encoding="utf-8").read(), _x)
        if hasattr(d, "name")}) if o.result.kind != "PROVED"]
    case("duke: the synthesiser alone is proved", not _bad, f"{_bad}")
    _dry = os.path.join(_t, "dry")
    compiled(_dd, _dc, _x, "main", _dry)

    def _play(song, font=_font()):
        r = subprocess.run([_dry], capture_output=True, input=b"HSY1"
                           + struct.pack("<I", len(song)) + song + font)
        v = struct.unpack(f"<{len(r.stdout) // 4}i", r.stdout)
        return v[::2], v[1::2]

    def _loud(v, a, b):
        """Root mean square between two times, over full scale."""
        w = v[int(a * 44100):int(b * 44100)]
        return (sum(q * q for q in w) / len(w)) ** .5 / 2 ** 24

    def _hz(v, a, b):
        w = v[int(a * 44100):int(b * 44100)]
        return sum(p < 0 <= q for p, q in zip(w, w[1:])) / (b - a)
    _on, _off = b"\x90\x3c\x7f", b"\x80\x3c\0"
    _l, _r = _play(_song((0, _on), (960, _off)))
    _a, _b = _loud(_l, .2, .8), _loud(_r, .2, .8)
    case("duke: both sides of a stereo sample sound", 1.9 < _a / _b < 2.1,
         f"{_a} {_b}")
    case("duke: at the pitch it was recorded", abs(_hz(_l, .2, .8) - 441) < 4,
         f"{_hz(_l, .2, .8)}")
    case("duke: and it ends", _loud(_l, 1.1, 1.2) == 0 if len(_l) > 53000
         else len(_l) < 53000)
    _l, _r = _play(_song((0, _on), (480, b"\xb0\x07\x32"),
                         (480, b"\xe0\0\x60"), (480, _off)))
    _a, _b = _loud(_l, .2, .45), _loud(_l, .6, .95)
    case("duke: the volume moves under a held note", 3.9 < _a / _b < 4.1,
         f"{_a / _b}")
    case("duke: and so does the pitch", abs(_hz(_l, 1.05, 1.45) - 467) < 4,
         f"{_hz(_l, 1.05, 1.45)}")
    _soft = b"\x90\x3c\x40"
    _a = _loud(_play(_song((0, _soft), (960, _off)))[0], .2, .8)
    _b = _loud(_play(_song((0, _soft), (960, _off)), _font(
        struct.pack("<HHhHH", 1282, 48, 0, 0, 0)))[0], .2, .8)
    case("duke: a font may say that velocity does not matter",
         3.8 < _b / _a < 4.2, f"{_b / _a}")
    # Fonts that lie. It says so or it plays; it does not go anywhere else.
    _f, _r = _font(), random.Random(3)
    _codes = set()
    for _ in range(60):
        _x = bytearray(_f)
        for _ in range(3):
            _x[_r.randrange(12, len(_x))] = _r.choice((0, 1, 127, 128, 255))
        _s = _song((0, _on), (96, _off))
        _codes.add(subprocess.run([_dry], capture_output=True, timeout=30, input=b"HSY1"
                                  + struct.pack("<I", len(_s)) + _s + bytes(_x)).returncode)
    case("duke: a damaged font is refused or played", _codes <= {0, 1, 2, 3},
         f"{_codes}")
    # Without its check the read is refuted.
    for _file, _old, _new, _fn in [
            ("song.hew", " && vs[i].v.p.stop <= sf.smpl_b / 2", "", "sing"),
            ("song.hew", "if stop - p < need { over(stop) } else",
             "if false { over(stop) } else", "read_event"),
            ("voice.hew", "if a1 - a2 < 268435456 && a1 + a2 > -268435456",
             "if a1 - a2 < 268435456", "low_pass")]:
        _dir = os.path.join(_t, _fn)
        shutil.copytree(DUKE, _dir)
        _src = open(os.path.join(_dir, _file), encoding="utf-8").read()
        with open(os.path.join(_dir, _file), "w", encoding="utf-8") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = {o.result.kind for o in hewvc.verify(
            hewc.program(os.path.join(_dir, _file))[1], {_fn})}
        case(f"duke: `{_fn}` without its check is refuted",
             _src.count(_old) == 1 and "REFUTED" in _kinds, f"{_kinds}")
