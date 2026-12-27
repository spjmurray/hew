"""The game's proofs, which `parts/duke_proved_*` and `duke_refuted_*` share out."""
import os
import shutil
import tempfile

from common import DUKE, case
import hewast
import hewc
import hewvc


# The game. All of it is proved before it is compiled, which takes some
# minutes; here is that it still hangs together, and proofs of the parts that
# read what a file says or keep something within bounds. Whether it is the
# same game is `worldcheck.py`'s to say, which needs the original.

# Each file, and the fewest obligations it has.
PROVED = (
    ("small", 100), ("seen", 150), ("ears", 450), ("mixer", 550),
    ("overlay", 150), ("things", 100), ("menu", 240), ("front", 65),
    ("tally", 115), ("film", 250), ("cinema", 120), ("fixtures", 1000),
    ("monitor", 190), ("mirror", 500), ("cut", 250), ("thrift", 180),
    ("stack", 400), ("sight", 200), ("tape", 250), ("words", 150),
    ("chart", 800), ("ink", 550), ("shoulder", 100), ("glass", 240),
    ("gear", 600), ("keys", 800), ("cheat", 600), ("hud", 1000),
    ("slime", 1700), ("con", 1000), ("load", 200), ("keep", 700),
    ("save", 100), ("options", 30), ("pane", 200), ("dash", 150),
    ("settled", 110), ("pcx", 90), ("lock", 50), ("dials", 50), ("coarse", 80),
    ("amp", 170), ("reel", 350), ("board", 65), ("bots", 1000), ("club", 380),
    ("talk", 230), ("totals", 140), ("contest", 35), ("shouts", 70),
    ("wire", 400))

# A check taken out of a function, which must then be refuted.
BROKEN = [
    ("settled.hew", "if size <= 64 { Fit(size) } else { Fit(8) }", "Fit(size)", "settling"),
    ("settled.hew", "while i < 19 && Letter", "while i < 20 && Letter", "spelt"),
    ("pcx.hew", "a < len(xs) && b < len(xs)", "a < len(xs)", "alike"),
    ("dials.hew", "if n > 28 { Dial(0) } else {", "if false { Dial(0) } else {", "brighter"),
    ("board.hew", "while on && i < 12", "while on && i < 13", "called"),
    ("menu.hew", "p.way == 2 && a + 15 < n", "p.way == 2", "browsed"),
    ("save.hew", "while i < 12 && Pos(i) < n", "while Pos(i) < n", "get_name"),
    ("lock.hew", "if i < len(w.m.walls)", "if true", "walls_locked"),
    ("reel.hew", "if len(d) <= 16384", "if true", "developed"),
    ("reel.hew", "if i + 1 >= len(xs) { on = false; true } else {", "if false { true } else {", "longest"),
    ("tape.hew", "while i < end && len(out) < 65536", "while len(out) < 65536", "as_it_was"),
    ("ears.hew", "len(e.voices) > 15 || ", "", "starts"),
    ("save.hew", " || n == 0 || n > 19 {", " || n == 0 {", "entry"),
    ("save.hew", "back < 0 || back > 11 {", "back < 0 {", "unpacked"),
    ("keep.hew", "if !r.ok || r.at >= len(xs) || most == 0", "if !r.ok || most == 0", "sevens"),
    ("menu.hew", "p.sign < 127 && n < 19", "p.sign < 127", "keyed"),
    ("mixer.hew", "let n = if left < 32768 { left } else { 32768 };", "let n = left;", "chunk"),
    ("mixer.hew", "sort == 1 && n >= 2", "sort == 1", "block"),
    ("menu.hew", "ours && e > i + 4", "ours", "about_one"),
    ("menu.hew", "if a < volumes(m) && (a == 0 || m.full)", "if a == 0 || m.full", "chosen"),
    ("world.hew", "if room == 0 { w.o.ss[i].x_repeat = 0; w.o.ss[i].y_repeat = 0; true } else {", "if false { true } else {", "drop_litter"),
    ("tally.hew", "n / 1560 % 60", "n / 1560", "timed"),
    ("film.hew", "while i < n && d + i < 64000", "while i < n", "painted"),
    ("film.hew", "if d + n > 64000 { 64000 } else { d + n }", "d + n", "along"),
    ("fixtures.hew", "if room > 0 { r % room } else { 0 }", "r % room", "melts"),
    ("monitor.hew", "if at > s.bytes || len(ys) > s.bytes - at { false } else { patch(s, at, ys) }", "patch(s, at, ys)", "pictured"),
    ("cut.hew", "a.point2 >= r.wall && a.point2 - r.wall < r.walls", "a.point2 >= r.wall", "knots"),
    ("thrift.hew", "while i <= z && i < len(bs)", "while i <= z", "wants"),
    ("thrift.hew", " && len(ns) < 4194304", "", "went"),
    ("thrift.hew", "min(m - at, 2048 - at % 2048)", "2048 - at % 2048", "poured"),
    ("font.hew", "|| f.at > a ||", "||", "placed"),
    ("cut.hew", "if n > MOST() { none } else {", "if false { none } else {", "cut"),
    ("mirror.hew", "if !old_one && len(r) < 64", "if !old_one", "added"),
    ("mirror.hew", "else { point(cs, a, b, c) } }", "else { stump(cs, a, b, c) } }", "trimmed"),
    ("stack.hew", "while i < 4096 && !is_marker", "while i <= 4096 && !is_marker", "marker"),
    ("stack.hew", "ok: q.sector < len(m.sectors), e: r", "ok: true, e: r", "beyond"),
    ("con.hew", "k == 107 && n >= 0 && n <= 3", "k == 107 && n >= 0", "aside"),
    ("words.hew", " || was.n > 5000000000000", "", "typed"),
    ("ink.hew", "&& len(ls) < 2048", "", "flats"),
    ("slime.hew", "if k > 4095 { true } else {", "if false { true } else {", "eats"),
    ("hud.hew", "let n = if q > 100 { 100 } else { q };", "let n = q;", "tripper"),
    ("chart.hew", "to >= len(m.sectors) || k >=", "k >=", "opening"),
    ("bots.hew", "if seen_[j].on || len(ss) >= 1025", "if seen_[j].on", "added"),
    ("bots.hew", "if j < 1024 { got = added", "if true { got = added", "walls_of"),
    ("club.hew", "if n + 1 < len(w.seats) { n + 1 } else { 0 }", "n + 1", "next_eyes"),
    ("totals.hew", "if n < len(names) { names[n].cs } else { none }", "names[n].cs", "standing"),
    ("talk.hew", "while i < len(t.lines) && i < 3", "while i < len(t.lines)", "utter"),
    ("talk.hew", "sign < 127 && len(t.typed) < 30", "sign < 127", "told_to"),
    ("shouts.hew", "if end - from < 104 {", "if false {", "before_maps"),
    ("shouts.hew", "if from <= size && n <= size - from {", "if from <= size {", "shout"),
    ("wire.hew", "while len(cs) < n && len(cs) < 44", "while len(cs) < n", "opened"),
    ("wire.hew", "clip(Pos(v) - 128, most)", "Pos(v) - 128", "signed_"),
    ("wire.hew", "len(rows) < many && (len(rows) + 1) * 8 * PACKET() <= len(xs)", "len(rows) < many", "exchanged"),
    ("wire.hew", "is_in(set_, n) || set_ + BIT(n) > 255", "is_in(set_, n)", "and_one"),
    ("works.hew", "if m_ > 1023 { false } else {", "if false { false } else {", "all_across"),
    ("works.hew", "if o > 4095 { false } else {\n        let q = w.o.ss[o].sector;", "if false { false } else {\n        let q = w.o.ss[o].sector;", "lit_as"),
    ("works.hew", "if q < len(m.walls) { unforced(m, q) } else { true }", "unforced(m, q)", "no_force"),
    ("machine.hew", "if by > 4095 || i > 4095 {", "if by > 4095 {", "warps"),
    ("contest.hew", "if c.level >= last { 0 } else { c.level + 1 }", "c.level + 1", "changed"),
    ("menu.hew", "if m.at == 0 { n - 1 } else { m.at - 1 }", "m.at - 1", "pointed")
]


def proved(rows):
    for _file, _least in rows:
        _x = os.path.join(DUKE, _file + ".hew")
        _own = {d.name for d in hewast.parse(open(_x, encoding="utf-8").read(), _x)
                if hasattr(d, "name")}
        _obs = hewvc.verify(hewc.program(_x)[1], _own)
        _bad = [(o.owner, o.kind) for o in _obs if o.result.kind != "PROVED"]
        case(f"duke: `{_file}` is proved", not _bad and len(_obs) >= _least,
             f"{len(_obs)} {_bad[:3]}")


def refuted(rows):
    with tempfile.TemporaryDirectory() as _t:
        for _file, _old, _new, _fn in rows:
            _dir = os.path.join(_t, _file + _fn)
            shutil.copytree(DUKE, _dir)
            _src = open(os.path.join(_dir, _file), encoding="utf-8").read()
            with open(os.path.join(_dir, _file), "w", encoding="utf-8") as _f:
                _f.write(_src.replace(_old, _new))
            _kinds = {o.result.kind for o in hewvc.verify(
                hewc.program(os.path.join(_dir, _file))[1], {_fn})}
            case(f"duke: `{_fn}` without its check is refuted",
                 _src.count(_old) == 1 and "REFUTED" in _kinds, f"{_kinds}")
