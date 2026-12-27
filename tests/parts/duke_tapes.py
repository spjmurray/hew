"""Duke Nukem 3D: recordings, films and typed words."""
import time as _time
import os
import random
import struct
import subprocess
import sys
import tempfile

from common import DUKE, case, deep_stack
import hewc

deep_stack()          # as it was when these ran after recurse.hew
# A recording is unpacked as it was packed, and a damaged one is refused or
# read, and does no more harm than that.
def _packed(b):
    """One block, as the original packs it: codes for the longest it has seen."""
    seen, codes, at = {bytes([i]): i for i in range(256)}, [], 0
    while at < len(b):
        n = 1
        while at + n < len(b) and b[at:at + n + 1] in seen:
            n += 1
        codes.append(seen[b[at:at + n]])
        seen[b[at:at + n + 1]] = 256 + len(codes) - 1
        at += n
    bits, wide, v, now = 0, 9, 0, 256
    for c in codes:
        v |= c << bits
        bits += wide
        now += 1
        wide += now >= 1 << wide
    v |= codes[-1] << bits                       # the last is said again
    size = (bits + wide) // 8                    # and cut short
    b = struct.pack("<HH", len(b), now) + (v & (1 << 8 * size) - 1).to_bytes(size, "little")
    return struct.pack("<H", len(b)) + b


with tempfile.TemporaryDirectory() as _t:
    _exe = os.path.join(_t, "tapecheck")
    hewc.build(os.path.join(DUKE, "tapecheck.hew"), "main", _exe)
    _r = random.Random(3)
    _want, _said = [], b""
    for _i in range(3000):
        _want.append((0 if _i < 900 else _r.randrange(-9, 9), _i // 40 % 5, _i % 700, -(_i // 7), _r.choice((0, 0, 4, 1 << 29))))
    _raw = [struct.pack("<bbhhI", *w) for w in _want]
    for _from in range(0, 3000, 2520):
        _last, _d = bytes(10), b""
        for _x in _raw[_from:_from + 2520]:
            _d += bytes(a - b & 255 for a, b in zip(_x, _last))
            _last = _x
        for _k in range(0, len(_d), 16380):
            _said += _packed(_d[_k:_k + 16380])
    _tape = struct.pack("<I4BH14x", 3000, 1, 10, 3, 0, 1) + _said
    _out = subprocess.run([_exe], input=_tape, capture_output=True)
    case("duke: a recording is unpacked as it was packed",
         _out.returncode == 0 and _out.stdout == struct.pack("<3I", 1, 11, 3) + b"".join(
             struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in _want), f"{_out.returncode} {len(_out.stdout)}")
    # Ours are packed as the original's are, by either edition's way, and read
    # back. That they are its own to the byte needs its own source to say.
    _put = os.path.join(_t, "reelcheck")
    hewc.build(os.path.join(DUKE, "reelcheck.hew"), "main", _put)
    _wild = [(_r.randrange(-127, 128), _r.randrange(-127, 128), _r.randrange(-32767, 32768),
              _r.randrange(-32767, 32768), _r.randrange(1 << 32)) for _ in range(1700)]
    for _label, _rows in (("a game", _want), ("one tick", _want[:1]), ("what will not pack", _wild)):
        for _new in (0, 1):
            _made = subprocess.run([_put], input=bytes([_new, 1, 11, 3, 1, 0, 0]) + b"".join(struct.pack("<bbhhI", *_w) for _w in _rows),
                                   capture_output=True).stdout
            _got = subprocess.run([_exe], input=_made, capture_output=True)
            case(f"duke: a recording of {_label} is one that can be read, {'later' if _new else 'first'} edition",
                 _got.returncode == 0 and _got.stdout == struct.pack("<3I", 1, 11, 3) + b"".join(
                     struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in _rows), f"{_got.returncode} {len(_made)}")
            if _new == 0 and _rows is _want:
                case("duke: and is as the original packs it", _made[24:] == _said, f"{len(_made)}")
    # The later edition's, whose head has the players' names and a map's in it.
    _new_said = subprocess.run([_put], input=bytes([1, 1, 11, 3, 1, 0, 0]) + b"".join(_raw), capture_output=True).stdout[675:]
    def _later(ver=116, players=1, calm=0, board=b""):
        _h = struct.pack("<I6BHH16x", 3000, ver, 1, 10, 3, 0, 0, players, calm)
        return _h.ljust(546, b"\0") + board.ljust(128, b"\0") + b"\1" + _new_said
    _new = subprocess.run([_exe], input=_later(), capture_output=True)
    case("duke: and so is one of the later edition's",
         _new.returncode == 0 and _new.stdout == _out.stdout, f"{_new.returncode} {len(_new.stdout)}")
    case("duke: and with the monsters off", subprocess.run([_exe], input=_later(calm=1), capture_output=True).returncode == 0)
    # Several players: each one's is how it differs from the same one's before,
    # and the head says how many, by what rules, and what they are called.
    for _n in (2, 3, 4, 5, 7, 8):
        _rows = [_r.choice(_wild[:9]) if _r.random() < .1 else _want[_k % 3000] for _k in range(_n * 5300 // _n)]
        _rows = _rows[:len(_rows) // _n * _n]
        _raw = [struct.pack("<bbhhI", *_w) for _w in _rows]
        _said, _each = b"", 16384 // (10 * _n) * 10 * _n
        for _from in range(0, len(_rows), 2520):
            _part = b"".join(_raw[_from:_from + 2520])
            _d = bytes(_a - _b & 255 for _a, _b in zip(_part, bytes(10 * _n) + _part))
            _said += b"".join(_packed(_d[_k:_k + _each]) for _k in range(0, len(_d), _each))
        for _new in (0, 1):
            _made = subprocess.run([_put], input=bytes([_new, 1, 11, 3, _n, 2, 0]) + b"".join(_raw), capture_output=True).stdout
            _got = subprocess.run([_exe], input=_made, capture_output=True)
            case(f"duke: what {_n} did is read as it was written, {'later' if _new else 'first'} edition",
                 _got.returncode == 0 and _got.stdout == struct.pack("<3I", 1, 11, 3) + b"".join(
                     struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in _rows), f"{_got.returncode} {len(_made)}")
            if _new == 0:
                case(f"duke: and what {_n} did is as the original packs it", _made[24:] == _said, f"{len(_made)} {len(_said)}")
            else:
                case(f"duke: with a head as the original's for {_n}", _made[:674 + _n] ==
                     struct.pack("<I6BHHiiii", len(_rows), 116, 1, 10, 3, 2, 1, _n, 0, 0, 0, 1, 0)
                     + b"".join(bytes([65 + _k]).ljust(32, b"\0") if _k < 8 else bytes(32) for _k in range(16)) + bytes(4 + 128) + b"\1" * _n)
    for _label, _bad in (("nine players", _later(players=9)), ("none", _later(players=0)), ("ticks for some of them only", _later(players=7)),
                         ("somebody's own map, where one of the game's should be", _later(board=b"MINE.MAP")), ("a later version yet", _later(ver=118))):
        _got = subprocess.run([_exe], input=_bad, capture_output=True)
        case(f"duke: but not with {_label}", _got.returncode == 2, f"{_got.returncode}")
    _codes = set()
    for _k in range(60):
        _b = bytearray(_tape)
        for _ in range(_r.randrange(1, 9)):
            _b[_r.randrange(len(_b))] = _r.randrange(256)
        _codes.add(subprocess.run([_exe], input=bytes(_b[:_r.randrange(len(_b))] if _k % 3 == 0 else _b),
                                  capture_output=True).returncode)
    case("duke: a damaged one is refused or read", _codes <= {0, 2} and 2 in _codes, f"{_codes}")

# A film: every picture is the one before and what has changed, said in all six
# ways. That it is what the original makes of it is `filmcheck.py`'s to say.
def _unwound(b, i, px):
    """The `i`th picture's changes, as the format has them."""
    k = next(k for k in range(256) if sum(struct.unpack_from("<2H", b, 1280 + 6 * k)) > i)
    p = 2816 + 65536 * k
    first, many = struct.unpack_from("<2H", b, p)
    sizes = struct.unpack_from(f"<{many}H", b, p + 8)
    s, d = p + 8 + 2 * many + sum(sizes[:i - first]), 0
    more = struct.unpack_from("<H", b, s + 2)[0] if b[s + 1] else 0
    s += 4 + more + more % 2
    while True:
        c, s = b[s], s + 1
        if c == 0:
            px[d:d + b[s]] = b[s + 1:s + 2] * b[s]
            d, s = d + b[s], s + 2
        elif c < 128:
            px[d:d + c], d, s = b[s:s + c], d + c, s + c
        elif c > 128:
            d += c - 128
        else:
            w, s = struct.unpack_from("<H", b, s)[0], s + 2
            if w == 0:
                return
            if w < 32768:
                d += w
            elif w < 49152:
                px[d:d + w - 32768], d, s = b[s:s + w - 32768], d + w - 32768, s + w - 32768
            else:
                px[d:d + w - 49152], d, s = b[s:s + 1] * (w - 49152), d + w - 49152, s + 1


with tempfile.TemporaryDirectory() as _t:
    sys.path.insert(0, DUKE)
    import filmcheck
    _exe = os.path.join(_t, "filmcheck")
    hewc.build(os.path.join(DUKE, "filmcheck.hew"), "main", _exe)
    _r, _ways = random.Random(11), set()
    _film = filmcheck.film(_r, 40, _ways)
    _px, _want = bytearray(64000), b""
    for _i in range(39):
        _unwound(_film, _i, _px)
        _want += _px
    _out = subprocess.run([_exe], input=_film, capture_output=True)
    case("duke: a film is unwound a picture at a time",
         _out.returncode == 0 and _out.stdout[768:] == _want and len(_px) == 64000 and len(_ways) == 6,
         f"{_out.returncode} {len(_out.stdout)}")
    _codes = set()
    for _k in range(40):
        _b = bytearray(_film)
        for _ in range(_r.randrange(1, 40)):
            _b[_r.choice((_r.randrange(8, 64), _r.randrange(1280, 1400), _r.randrange(2816, len(_b))))] = _r.randrange(256)
        _b[10:12] = b"\0\0"                             # not sixteen million pictures
        _b[9] = 0
        _codes.add(subprocess.run([_exe], input=bytes(_b[:_r.randrange(len(_b))] if _k % 3 == 0 else _b),
                                  capture_output=True).returncode)
    case("duke: a damaged one is refused or shown", _codes <= {0, 1} and 0 in _codes, f"{_codes}")

# Typing the words that make it easier, against the original's way of it: a
# letter at a time, laid beside each word in turn.
_WORDS = ("cornholio stuff scotty## coords view time . cashman items rate skill# beta hyper monsters . . todd "
          "showmap kroz allen clip weapons inventory keys debug").split()
# The whole game has one more, and two digits for a level.
_MORE = [{"scotty##": "scotty###"}.get(w, w) if k != 6 else "unlock" for k, w in enumerate(_WORDS)]


def _typing(keys, hardest, words):
    state, buf, out = "", "", bytearray()
    for c in keys:
        said = 26
        if state != "dn":
            if c == "d":
                state = "d"
            elif state == "d" and c == "n":
                state, buf, said = "" if hardest else "dn", "", 27 if hardest else 26
            else:
                state = ""
        else:
            buf += c
            fits = [k for k, w in enumerate(words) if len(w) >= len(buf) and all(
                a == b or b == "#" and a.isdigit() for a, b in zip(buf, w))]
            if c == " " or not fits:
                state = ""
            elif len(words[fits[0]]) == len(buf):
                state, said = "", fits[0]
        out.append(said)
    return bytes(out)


def _key(c):
    return 44 if c == " " else 39 if c == "0" else 29 + int(c) if c.isdigit() else ord(c) - 93


with tempfile.TemporaryDirectory() as _t:
    _exe = os.path.join(_t, "wordcheck")
    hewc.build(os.path.join(DUKE, "wordcheck.hew"), "main", _exe)
    _r = random.Random(5)
    _keys = []
    for _i in range(4000):
        _w = "".join(_r.choice("0123456789") if c == "#" else c for c in _r.choice(_WORDS + _MORE).replace(".", ""))
        if _i % 3 == 0 and _w:
            _k = _r.randrange(len(_w))
            _w = _w[:_k] + _r.choice(["", _r.choice("abcdeinostw019 ")]) + _w[_k + _r.randrange(2):]
        _keys.append(_r.choice(("dn", "dn", "dn", "dn", "ddn", "d n", "n")) + _w)
    _keys = "".join(_keys)
    for _hard, _which, _says in ((0, _WORDS, "duke: a word is known when it is typed"),
                                 (1, _WORDS, "duke: and none is at the hardest"),
                                 (2, _MORE, "duke: and so are those of the whole game")):
        _want = _typing(_keys, _hard % 2, _which)
        _out = subprocess.run([_exe], input=bytes([_hard]) + bytes(map(_key, _keys)), capture_output=True)
        case(_says,
             _out.returncode == 0 and _out.stdout == _want
             and set(_want) == ({26, 27} if _hard % 2 else {26} | {k for k, w in enumerate(_which) if w != "."}),
             f"{_out.returncode} {next((i for i, (a, b) in enumerate(zip(_out.stdout, _want)) if a != b), None)}")
    # A pipe hands over what it has: one that is slow to fill is not the end.
    with subprocess.Popen([_exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as _p:
        try:
            _p.stdin.write(bytes(100))
            _p.stdin.flush()
            _time.sleep(.2)
            _p.stdin.write(bytes(901))
            _p.stdin.close()
        except BrokenPipeError:
            pass
        _got = len(_p.stdout.read())
    case("duke: and what is typed slowly is all heard", _got == 1000, f"{_got}")
