"""Duke Nukem 3D: what goes between machines, and who carries it."""
import os
import struct
import sys

from common import DUKE, case, deep_stack
import hewc
import hewrun
from hewrun import Interp

deep_stack()          # as it was when these ran after recurse.hew
_rec = hewrun.Record
# Several machines: what goes between them, and who carries it. That they stay
# the same is `netcheck.py`'s to say.
_p = os.path.join(DUKE, "wire.hew")
_it = Interp(hewc.program(_p)[0], _p)
_wish = lambda *a: _rec("Wish", dict(zip(("ahead", "aside", "turn", "look", "keys", "aiming", "told", "east", "south"), a + (False, 0, 0))))
_sent = _rec("Packet", {"here": True, "wish": _wish(-80, 90, -127, 5, 4026531877, True), "locked": True, "done": 70000, "sum": 4000000000, "lag": 3,
                        "tiding": _rec("Tiding", {"deed": 1, "to": 5, "n": 9, "cs": [_rec("Digit", {"d": _k}) for _k in b"HELLO"]})})
_xs = _it.call("sealed", [[], _sent])
_got = _it.call("opened", [_xs, 0])
case("duke: what is sent is what comes", len(_xs) == 72 and str(_got).replace("hud$", "") == str(_sent), f"{_got}")
_got = _it.call("opened", [[_rec("Byte", {"b": 255})] * 80, 8])
case("duke: and what no machine would send is made into something that can be done",
     [_got.fields["wish"].fields[_k] for _k in ("ahead", "aside", "turn", "look")] == [90, 90, 127, 127]
     and [_d.fields["d"] for _d in _got.fields["tiding"].fields["cs"]] == [32] * 44, f"{_got}")
_c = _it.call("as_contest", [2 + 1 * 4 + 10 * 16 + 3 * 256 + 1024 + 4096])
case("duke: a game is told as a number", _it.call("in_one", [_c]) == 2 + 1 * 4 + 10 * 16 + 3 * 256 + 1024 + 4096 and _c.fields["level"] == 10, f"{_c}")
_w = _it.call("unwired", [True])
_w.fields["sent"] = 5
_got = [_it.call("early", [_w]) for _ in range(33)]
case("duke: whose ticks wait the longest lets one go by", _got == [False] * 32 + [True], f"{_got}")
_w.fields["theirs"] = 5
case("duke: but not if everybody's do", not any(_it.call("early", [_w]) for _ in range(33)))
_row = lambda *ps: _rec("Turns", {"ps": [_it.call("opened", [_xs, 0]) for _k in range(8)]})
_t = _row()
for _k, _q in enumerate(_t.fields["ps"]):
    _q.fields.update(here=_k < 2, done=7, sum=99)
_w.fields["sums"][7].fields.update(at=7, sum=99)
_it.call("compares", [_w, _t, 0])
_same = _w.fields["apart"]
_t.fields["ps"][1].fields["sum"] = 98
_it.call("compares", [_w, _t, 0])
case("duke: two that come to differ are found out", (_same, _w.fields["apart"]) == (False, True))
case("duke: and all have to be ready", [_it.call("all_of_them", [_t, _k]) for _k in (0, 1, 2, 3)] == [False, False, False, True])
sys.path.insert(0, DUKE)
import relay, socket, time                                          # noqa: E402
_a, _b = socket.socketpair()
_c, _d = socket.socketpair()
_ts = [relay.Table(_k, 3) for _k in range(3)]
_ts[0].link(1, _a), _ts[1].link(0, _b), _ts[0].link(2, _c), _ts[2].link(0, _d)
_p72 = lambda n, t: bytes([128] * 4) + struct.pack("<IBBBB", 0, 4, 0, 0, 0) + bytes([n, t]) + bytes(58)
for _t in _ts:
    _t.start()


def _come(t, n):
    out, end = b"", time.time() + 10
    while len(out) < n * 576 and time.time() < end:
        out += t.ticks()[4:]
        time.sleep(.005)
    return out


for _t in _ts:
    _t.mine(_p72(_t.me, 0) + _p72(_t.me, 1))
_got = [_come(_t, 2) for _t in _ts]
case("duke: everybody gets everybody's ticks, in order",
     _got[0] == _got[1] == _got[2] and [_got[0][576 * _t + 72 * _n + 12:][:2] for _t in range(2) for _n in range(3)]
     == [bytes([_n, _t]) for _t in range(2) for _n in range(3)])
_ts[1].mine(_p72(1, 2))
time.sleep(.1)
_ts[1].close()
for _t in (_ts[0], _ts[2]):
    _t.mine(b"".join(_p72(_t.me, _k) for _k in (2, 3, 4)))
_got = [_come(_t, 3) for _t in (_ts[0], _ts[2])]
case("duke: and somebody who goes is gone at the same one for all",
     _got[0] == _got[1] and [(_got[0][576 * _t + 72 + 8], _got[0][576 * _t + 72 + 9]) for _t in range(3)] == [(4, 0), (4, 255), (0, 0)])
_ts[0].close()
