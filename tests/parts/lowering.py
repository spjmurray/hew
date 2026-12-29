"""The standard library, and how the backend lays out what it compiles."""
import os
import re
import sys

from common import ROOT, case, deep_stack
import hewvc
from hewast import TypeDecl as _TD, parse
from hewrun import Checker, Interp

deep_stack()          # as it was when these ran after recurse.hew
# ───────────────────────────────────────────────────────────── summary

# ── the standard library
import subprocess as _sp                                             # noqa: E402
import tempfile as _tf                                               # noqa: E402
import hewc as _hc                                                   # noqa: E402
_HEW = os.path.join(ROOT, "interpreter", "hew.py")
_g = _sp.run([sys.executable, os.path.join(ROOT, "tools", "library.py"),
              "--check"], text=True, capture_output=True)
case("docs/LIBRARY.md is what std/ says", _g.returncode == 0, _g.stdout)
_g = _sp.run([sys.executable, _HEW, "check",
              os.path.join(ROOT, "std", "bytes.hew")], text=True,
             capture_output=True)
case("std/bytes is proved", _g.returncode == 0, _g.stdout)
with _tf.TemporaryDirectory() as _t:
    _p = os.path.join(_t, "p.hew")
    with open(_p, "w") as _f:
        _f.write("""use io { Byte, write }
use bytes { read_all, le16, le32, put_le32, put_number, put_byte, inside }
fn main() -> u8 uses { io.read, io.write, clock.deadline }
{ let input = read_all(); let xs = input.bytes; let out: list<Byte> = [];
  if inside(0, 8, len(xs)) {
      put_number(out, le32(xs, 0), 1); put_byte(out, 32);
      put_number(out, le16(xs, 4), 3); put_byte(out, 32);
      put_number(out, 18446744073709551615, 20); put_byte(out, 32);
      put_number(out, 0, 0); put_byte(out, 32);
      put_le32(out, le32(xs, 4)) };
  write(out, 0, len(out)); if input.whole { 0 } else { 1 } }""")
    # A whole file is not copied to give its bytes a name.
    _c = _hc.compile_c(_p, "main")
    case("a field read for the last time is moved, not copied",
         "_copy(&v_xs" not in _c, "")
    _hc.build(_p, "main", os.path.join(_t, "p"))
    for _in in (b"\0" * 8, b"\xff" * 8, bytes(range(1, 9))):
        _a, _b = (int.from_bytes(_in[:4], "little"),
                  int.from_bytes(_in[4:6], "little"))
        _want = b"%d %03d 18446744073709551615 0 " % (_a, _b) + _in[4:]
        for _how, _cmd in (("compiled", [os.path.join(_t, "p")]),
                           ("interpreted", [sys.executable, _HEW, "run", _p,
                                            "main"])):
            _g = _sp.run(_cmd, input=_in, capture_output=True)
            case(f"std/bytes, {_how}, on {_in.hex()}",
                 _g.returncode == 0 and _g.stdout == _want, str(_g.stdout))

# ── a choice on loaded data that feeds an index stays a branch
_src = """type C = { v: u32 }
fn pick(xs: list<C>, k: u32, x: u32) -> u32 requires k < len(xs)
    ensures result <= k uses { } { if xs[k].v < x { k } else { 0 } }
fn go(xs: list<C>, x: u32) -> u32 requires len(xs) >= 1 uses { }
{ let k = pick(xs, 0, x); %s }"""
import hewc as _hewc                                                 # noqa: E402
for _use, _n in (("xs[k].v", 1), ("k", 0)):
    _d = parse(_src % _use, "steer.hew")
    _c = Checker(_d, "steer.hew")
    _c.check()
    _got = len(_hewc.Emitter(_d, _c, "steer.hew").steers)
    case(f"a choice returned to a caller is steered: {_use}", _got == _n,
         str(_got))

# ── neighbouring bytes put together are one load, the low bytes of a number
# appended are one store, and neither changes an answer
def _together():
    rec, one = "type B = { b: u8 }\n", "xs[at + %d].b"
    head = """fn get(xs: list<%s>, at: u32) -> u64
    requires at <= len(xs), len(xs) - at >= 9 uses { } { %s }
"""
    le = "let a: u64 = xs[at].b; let b: u64 = xs[at + 1].b; "
    for label, elem, body, want in (
            ("two", "B", le + "b * 256 + a", "hew_le16("),
            ("the other way round", "B", le + "a * 256 + b",
             "hew_be16("),
            ("bare bytes, from 3 on", "u8", "let a: u64 = xs[at + 3]; "
             "let b: u64 = xs[at + 4]; a + 256 * b", "at + p_at + 3)"),
            ("eight, by way of four", "B",
             "let a: u64 = four(xs, at + 1); let b: u64 = four(xs, at + 5); "
             "b * 4294967296 + a", "hew_le64("),
            ("a gap", "B", "let a: u32 = xs[at].b; "
             "let b: u32 = xs[at + 2].b; b * 256 + a", None),
            ("three", "B", le + "let c: u64 = xs[at + 2].b; "
             "c * 65536 + b * 256 + a", None),
            ("a wrong weight", "B", le + "b * 255 + a", None),
            ("one twice", "B", le + "b * 256 + a + a", None),
            ("something added", "B", le + "b * 256 + a + 1", None)):
        src = rec + head % (elem, body)
        if "four" in body:
            src += """fn four(xs: list<B>, at: u32) -> u32
    requires at <= len(xs), len(xs) - at >= 4 uses { }
{ let a: u32 = xs[at].b; let b: u32 = xs[at + 1].b;
  let c: u32 = xs[at + 2].b; let d: u32 = xs[at + 3].b;
  d * 16777216 + c * 65536 + b * 256 + a }
"""
        src += """fn go(seed: u32, at: u32) -> u64
    requires at <= 11 uses { clock.deadline }
{ let xs: list<%s> = [];
  while len(xs) < 20 invariant len(xs) <= 20 decreases 20 - len(xs)
  { xs = append(xs, %s) }; get(xs, at) }
type Oct = u8 where this <= 255
""" % (elem, "B { b: %s }" % _oct if elem == "B" else _oct)
        _both(f"bytes together: {label}", src, want,
              [(n, at) for n in (1, 2, 3) for at in (0, 1, 7, 11)])
    loop = """use io { Byte }
use bytes { put_byte }
type Oct = u8 where this <= 255
fn low(out: &mut list<Byte>, v: %s, n: u32) -> bool
    requires n <= 12, len(out) <= 100
    ensures len(out) <= old(len(out)) + 13 uses { clock.deadline }
{ let rest = v; let left = n;
  while left > 0
    invariant left <= n, n <= 12, old(len(out)) <= 100,
              len(out) == old(len(out)) + (n - left) decreases left
  { out = append(out, Byte { b: Oct(%s) }); %s };
  put_byte(out, Oct(rest %% 256)); true }
fn go(v: u64, n: u32) -> list<Byte> requires n <= 12 uses { clock.deadline }
{ let out: list<Byte> = []; low(out, %s, n); low(out, %s, 12 - n);
  low(out, 5, n); out }
"""
    down, wide = "rest = rest / 256; left = left - 1", ("v", "v")
    some = "type Half = u32 where this <= 4294967295\n"
    half = ("Half(v % 4294967296)",) * 2
    for label, parts, want in (
            ("eight at most", ("u64", "rest % 256", down, *wide),
             "hew_put64("),
            ("counted first", ("u64", "rest % 256",
                               "left = left - 1; rest = rest / 256", *wide),
             "hew_put64("),
            ("from a u32", ("u32", "rest % 256", down, *half), "hew_put64("),
            ("not the low byte", ("u64", "rest % 255", down, *wide), None),
            ("not a byte down", ("u64", "rest % 256",
                                 "rest = rest / 128; left = left - 1", *wide),
             None)):
        _both(f"bytes appended: {label}", loop % parts + some, want,
              [(v, n) for v in (0, 1, 255, 0x1122334455667788, 2 ** 64 - 1)
               for n in (0, 1, 7, 8, 9, 12)])


_oct = "Oct(scatter(seed, len(xs), 255))"


def _both(label, src, want, args):
    """Proved, with `want` in its C or neither idiom at all, and the same
       compiled as interpreted."""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src)
        c = _hc.compile_c(p, "go")
        code = c[c.index("static uint64_t f") if "static uint64_t f" in c
                 else c.index("static bool f"):]
        case(label, want in code if want else
             "= hew_le" not in code and "= hew_be" not in code
             and "hew_put64(" not in code, "")
        _sp.run(_hc.CC + ["-x", "c", "-", "-o", b, "-lm"], input=c, text=True,
                check=True)
        it, bad = Interp(_hc.program(p)[0], p), []
        for a in args:
            out = _sp.run([b, *map(str, a)], capture_output=True, text=True)
            say = it.call("go", list(a))
            if isinstance(say, list):
                got = [int(x) for x in re.findall(r"b: (\d+)", out.stdout)]
                say = [x.fields["b"] for x in say]
            else:
                got = int(out.stdout.split("=")[1]) if out.stdout else None
            if got != say:
                bad.append((a, got, say, out.stderr))
        case(f"{label}: compiled as interpreted", not bad, str(bad[:2]))


_together()


def _numbers():
    """std's `put_number`, with Python's."""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write("""use io { Byte }
use bytes { put_number, put_byte }
fn go(ns: list<u64>, width: u32) -> list<Byte>
    requires len(ns) <= 1000, width <= 20 uses { clock.deadline }
{ let out: list<Byte> = []; let i = 0;
  while i < len(ns)
    invariant i <= len(ns), len(ns) <= 1000, width <= 20, len(out) <= i * 21
    decreases len(ns) - i
  { put_number(out, ns[i], width); put_byte(out, 32); i = i + 1 }; out }
""")
        _hc.build(p, "go", b)
        near = sorted({n for d in range(20) for k in (1, 2, 9)
                       for n in (k * 10 ** d - 1, k * 10 ** d, k * 10 ** d + 1)
                       if n < 2 ** 64} | {2 ** 64 - 1, 12345678901234567890}
                      | {7 ** k for k in range(22)})
        it = Interp(_hc.program(p)[0], p)
        for w in range(21):
            want = "".join(f"{n:0{w}d} " for n in near)
            o = _sp.run([b, str(near), str(w)],
                        capture_output=True, text=True)
            got = "".join(chr(int(x)) for x in
                          re.findall(r"b: (\d+)", o.stdout))
            case(f"put_number, {w} wide, compiled", got == want,
                 got[:200] + o.stderr)
            if w in (0, 9, 20):         # which is slow, so a few
                few = near[w % 7::7]
                say = "".join(chr(x.fields["b"]) for x in
                              it.call("go", [few, w]))
                case(f"put_number, {w} wide, interpreted",
                     say == "".join(f"{n:0{w}d} " for n in few), say[:200])

        # Its digits are not in its contract, and there are few enough to try.
        with open(p, "w") as f:
            f.write("""use bytes { eight_digits }
fn go(n: u32) -> u32 requires n <= 100000000 uses { clock.deadline }
{ let v = 0; let wrong = 0;
  while v < n invariant v <= n, n <= 100000000, wrong <= v decreases n - v
  { let x = eight_digits(v); let y: u64 = 0; let r = v; let k = 0;
    while k < 8 invariant k <= 8, r <= 99999999 decreases 8 - k
    { y = y % 72057594037927936 * 256 + (48 + r % 10); r = r / 10; k = k + 1 };
    if x != y { wrong = wrong + 1 }; v = v + 1 }; wrong }
""")
        _hc.build(p, "go", b)
        o = _sp.run([b, "100000000"], capture_output=True, text=True).stdout
        case("eight_digits is right for all hundred million",
             o == "go(100000000) = 0\n", o)


_numbers()

# ── a large record is kept in one piece, or each call it is lent to costs a
# copy of all of it
def _whole():
    src = """type C = { v: u32 }
type Big = { xs: list<C>, %s }
fn step(b: &mut Big, i: u32) -> bool requires len(b.xs) == 4
    ensures len(b.xs) == 4 uses { } { %s; b.xs[i %% 4].v = i; true }
fn go(n: u32) -> u32 uses { clock.deadline }
{ let z = C { v: 0 }; let ys = [z, z, z, z]; let b = Big { xs: ys, %s }; let i = 0;
  while i < n invariant i <= n, len(b.xs) == 4 decreases n - i
  { step(b, i); i = i + 1 };
  %s }"""
    fs = [f"f{i}" for i in range(40)]
    src %= (", ".join(f"{f}: u32" for f in fs),
            "; ".join(f"b.{f} = b.{f} ^ i" for f in fs),
            ", ".join(f"{f}: {i}" for i, f in enumerate(fs)),
            " ^ ".join(["b.xs[1].v"] + [f"b.{f}" for f in fs]))
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src)
        c = _hc.compile_c(p, "go")
        case("a record is kept in one piece, if it is large",
             re.search(r"HEW_WHOLE\(v_b_\d+\)", c) is not None
             and re.search(r"HEW_WHOLE\(v_ys_\d+\)", c) is None, "")
        say = Interp(_hc.program(p)[0], p).call("go", [9])
        for split in ("128", "0", "1000000"):
            _sp.run(_hc.CC + [f"-DHEW_SPLIT={split}", "-x", "c", "-", "-o", b,
                              "-lm"], input=c, text=True, check=True)
            o = _sp.run([b, "9"], capture_output=True, text=True).stdout
            case(f"and the answer is the same, over {split}",
                 o == f"go(9) = {say}\n", o)


_whole()

# ── a choice between neighbours that leads to the next is fetched for, and
# is no branch
def _strides():
    src = """type C = { v: u32 }
fn made(n: u32, seed: u64) -> list<C> requires n <= 1000
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<C> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, C { v: scatter(seed, len(xs), 7) }) }; xs }
fn go(n: u32, seed: u64) -> u32 requires n >= 1, n <= 1000
    uses { clock.deadline }
{ let xs = made(n, seed); let i = 0; let h: u32 = 0;
  while %s < len(xs) invariant i < len(xs) decreases len(xs) - i
  { let l = %s; let k = if %s;
    i = %s; h = (h %% 65521 * 3 + xs[k].v %% 8 + k) %% 65521 }; h }"""
    less = "l + 1 < len(xs) && xs[l + 1].v < xs[l].v { l + 1 } else { l }"
    more = "l + 1 >= len(xs) || xs[l].v <= xs[l + 1].v { l } else { 1 + l }"
    for label, line, pick, to, want in (
            ("the lesser", "2 * i + 1", less, "k", 1),
            ("the other way up", "2 * i + 1", more, "k", 1),
            ("three apart", "i * 3 + 1", less, "k", 1),
            ("no multiple", "i + 1", less, "k", 0),
            ("it does not go round", "2 * i + 1", less, "l", 0),
            ("not neighbours in the test", "2 * i + 1",
             "l + 1 < len(xs) && xs[l + 1].v < xs[i].v { l + 1 } else { l }",
             "k", 0),
            ("a different neighbour", "2 * i + 1",
             "l + 2 < len(xs) && xs[l + 1].v < xs[l].v { l + 2 } else { l }",
             "k", 0)):
        with _tf.TemporaryDirectory() as t:
            p = os.path.join(t, "p.hew")
            with open(p, "w") as f:
                f.write(src % (line, line, pick, to))
            d, c = _hewc.program(p)
            got = len(_hewc.Emitter(d, c, p).strides)
            case(f"neighbours: {label}", got == want, str(got))
            if want:
                case(f"neighbours: {label}, proved", not [
                    o for o in hewvc.verify(c) if o.result.kind != "PROVED"])
            _sp.run(_hewc.CC + ["-x", "c", "-", "-o", os.path.join(t, "p")],
                    check=True, text=True, input=_hewc.emit(d, c, p, "go"))
            for n in (1, 2, 3, 4, 7, 100):
                for seed in (1, 2, 3):
                    out = _sp.run([os.path.join(t, "p"), str(n), str(seed)],
                                  capture_output=True, text=True)
                    say = Interp(d, p).call("go", [n, seed])
                    if out.stdout != f"go({n}, {seed}) = {say}\n":
                        case(f"neighbours, compiled: {label}, {n} {seed}",
                             False, f"{out.stdout}{out.stderr} not {say}")
                        break


_strides()


# ── a value that is replaced is given back then, not when the function ends
def _replaced():
    src = """use io { Byte }
fn made(n: u32) -> list<Byte> requires n <= 50000000
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<Byte> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, Byte { b: 7 }) }; xs }
fn go(n: u32) -> u32 requires n <= 50000000 uses { clock.deadline }
{ let xs = made(n); let a = len(xs); xs = made(1);
  let ys = made(n); let b = len(ys); ys = made(2);
  if a == b { len(xs) + len(ys) } else { 0 } }"""
    with _tf.TemporaryDirectory() as t:
        p = os.path.join(t, "p.hew")
        with open(p, "w") as f:
            f.write(src)
        _hc.build(p, "go", os.path.join(t, "p"))
        # Room for one of the two, which is 64 MB once it has doubled.
        o = _sp.run(["sh", "-c", 'ulimit -v 110000; exec "$0" 50000000',
                     os.path.join(t, "p")], capture_output=True, text=True)
        case("a list that is replaced is given back at once",
             o.stdout == "go(50000000) = 3\n", o.stdout + o.stderr)


_replaced()

# ── what a program held when it held the most, by the line that asked for it
def _held():
    src = """use io { Byte, read }
fn made(n: u32) -> list<Byte> requires n <= 50000000
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<Byte> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, Byte { b: 7 }) }; xs }
fn main() -> u8 uses { io.read, clock.deadline }
{ let small = made(1000000);
  let in: list<Byte> = [];
  read(in, 30000000);
  let big = made(20000000);
  let n = len(big);
  big = made(5);
  if len(small) + len(big) + n + len(in) == 21000008 { 0 } else { 1 } }"""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src.replace("let in:", "let got:").replace("read(in", "read(got")
                    .replace("len(in)", "len(got)"))
        _hc.build(p, "main", b, ["-DHEW_MEMORY"])
        o = _sp.run([b], input=b"abc", capture_output=True)
        said = o.stderr.decode()
        rows = {(w[-2], w[-1]): (float(w[0]), float(w[1]), int(w[2])) for w in
                (x.split() for x in said.splitlines()[2:])}
        case("memory by line: the program is not changed by it",
             (o.returncode, o.stdout) == (0, b""), str(o))
        # The small, the large, and the one about to take the large one's place.
        lists = rows.get(("p.hew:6", "made"), (0, 0, 0))
        case("memory by line: what was held at the peak, and what was touched",
             lists[2] == 3 and 19 < lists[0] < 21 and 31 < lists[1] < 34, said)
        case("memory by line: a read is by who called it, and room is not use",
             not any(w == "read" for _, w in rows) and "of 6" in said.split("\n")[0],
             said)
        c = _hc.compile_c(p, "main")
        plain = [_sp.run(_hc.CC + ["-S", "-x", "c", "-", "-o", "-"], text=True,
                         input=x, capture_output=True).stdout
                 for x in (c, re.sub(r"\n *HEW_FOR\(\"[^\n]*", "", c))]
        case("memory by line: nothing is left of it in an ordinary build",
             "HEW_FOR(\"" in c and plain[0] == plain[1] != "", "")


_held()

# ── what no running code reads is not in the compiled program
def _unread():
    import hewdead
    head = """type N = { v: u32 }
type R = { a: u32, b: u32 }
fn bump(n: &mut N) -> u32 requires n.v < 50 ensures n.v == old(n.v) + 1
{ n.v = n.v + 1; n.v }
fn second(a: u32, b: u32) -> u32 { b }
fn mark(xs: &mut list<N>, i: u32, v: u32) -> bool requires i < len(xs)
    ensures len(xs) == old(len(xs)) { xs[i].v = v; true }
fn go(x: u32, y: u32) -> u32 requires x < 9, y < 9 uses { clock.deadline }
{ let n = N { v: x }; let xs = [N { v: 1 }, N { v: 2 }]; """
    # What is asked for, and what the C must say or must not.
    cases = {
        "a field": ("let r = R { a: x, b: y }; r.b", None, "m_a"),
        "a field that takes doing something": (
            "let r = R { a: bump(n), b: y }; r.b * 100 + n.v", "_bump", None),
        "an argument that does": (
            "let k = second(bump(n), y); k % 10 * 100 + n.v % 100", "_bump", None),
        "a variable that does": (
            "let k = bump(n); let k2 = bump(n); n.v", "_bump", None),
        "a write that nobody reads": (
            "let r = R { a: x, b: y }; r.a = 7; r.b", None, "m_a"),
        "a write through what is lent": (
            "let m = mark(xs, 1, y); xs[0].v % 10 * 100 + xs[1].v % 10", "_mark", None),
        "a copy that is written": (
            "let r = R { a: x, b: y }; let q = r; q.a = 7; "
            "r.a * 100 + q.a", "m_a", "m_b"),
        "both arms": (
            "let r = R { a: x, b: y }; "
            "if x < y { let t = bump(n); r = R { a: 1, b: 2 }; true } "
            "else { r.a = 3; true }; r.b * 100 + n.v", "_bump", "m_a"),
        "the same name elsewhere": (
            "let v = 0; let i = 0; while i < x + 1 invariant i <= x + 1, "
            "v <= 9 * i decreases 9 - i { v = v + y; i = i + 1 }; v",
            None, "bump"),
        "a comparison of all of it": (
            "let r = R { a: x, b: y }; let q = R { a: 1, b: y }; "
            "if r == q { 1 } else { 0 }", "m_a", None)}
    with _tf.TemporaryDirectory() as t:
        for i, (what, (body, has, lacks)) in enumerate(cases.items()):
            f, b = os.path.join(t, f"{i}.hew"), os.path.join(t, f"{i}")
            with open(f, "w") as h:
                h.write(head + body + " }\n")
            try:
                c = _hc.compile_c(f, "go")
                _hc.build(f, "go", b)
            except _hc.Refused as e:
                case(f"never read: {what}", False, str(e))
                continue
            decls, _ = _hc.program(f)
            said = [(_sp.run([b, str(x), str(y)], text=True, timeout=10,
                             capture_output=True).stdout.strip(),
                     f"go({x}, {y}) = "
                     f"{Interp(decls, f).call('go', [x, y])}")
                    for x, y in ((0, 0), (1, 5), (8, 3), (4, 4))]
            case(f"never read: {what}",
                 all(g == w for g, w in said) and (has is None or has in c)
                 and (lacks is None or lacks not in c), f"{said}")
    f = os.path.join(ROOT, "benchmarks/vacid/heapsort.hew")
    decls, c = _hc.program(f)
    why = []
    out, _ = hewdead.prune(decls, c, f, "main", why)
    left = {f"{d.name}.{x.name}" for d in out if isinstance(d, _TD)
            for x in d.fields}
    case("never read: which item is which, that only the proof of a heap asks",
         not why and "Item.v" in left and not left & {
             "Item.id", "Heap.at", "Moved.from", "Moved.to"}, f"{why} {left}")


_unread()

# ── a list of a length that its type gives is in the record that has it
def _flat():
    src = """type F = { v: i32 }
type V = { x: list<F> } where len(x) == 3
type M = { r: list<V>, tag: u32 } where len(r) == 2
type G = { x: list<F> } where len(x) == 3
type Three = list<F> where len(this) == 3
type H = { x: Three }
type B = { x: list<F>, y: list<F> } where len(x) == 3, len(y) >= 1
fn put(xs: &mut list<F>, i: u32, v: i32) -> bool requires i < len(xs)
    ensures len(xs) == old(len(xs)) { xs[i].v = v; true }
fn swapped(v: V) -> V { V { x: [v.x[2], v.x[1], v.x[0]] } }
fn sum3(xs: list<F>) -> i64 requires len(xs) == 3
{ let a: i64 = xs[0].v; let b: i64 = xs[1].v; let c: i64 = xs[2].v; a * 100 + b * 10 + c }
fn fresh(a: i32) -> list<F> ensures len(result) == 3 { [F { v: a }, F { v: 8 }, F { v: 9 }] }
fn reset(xs: &mut list<F>) -> bool ensures len(xs) == 3 { xs = fresh(7); true }
fn again(xs: &mut list<F>) -> bool ensures len(xs) == 3 { reset(xs) }
fn wide(v: V, w: &mut V) -> i32 { w.x[0].v = v.x[1].v; v.x[2].v }
type Out = { a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, i: i64, n: u32, m: M, k: H, l: B }
fn go(a: i32, b: i32) -> Out
{ let v = V { x: [F { v: a }, F { v: b }, F { v: 5 }] };
  let w = swapped(v);
  let m = M { r: [v, w], tag: 4 };
  put(m.r[1].x, 0, 42);
  let c = m;
  c.r[0].x[1].v = -1;
  c.r[0].x = m.r[1].x;
  let keep = m.r[0].x;
  put(keep, 2, 77);
  let g = G { x: fresh(a) };
  again(g.x);
  let k = H { x: Three(fresh(b)) };
  k.x[2].v = 3;
  let y = v.x; v.x = w.x; v.x = v.x;
  let u = B { x: y, y: keep };
  u.y = append(u.y, F { v: 1 });
  let z = wide(v, w); let q = if a < b { v } else { w };
  Out { a: sum3(v.x), b: sum3(w.x), c: sum3(m.r[0].x), d: sum3(m.r[1].x), e: sum3(c.r[0].x),
        f: sum3(c.r[1].x), g: sum3(g.x), h: sum3(q.x), i: z, n: len(m.r[0].x) + len(u.y),
        m: m, k: k, l: u } }
"""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src)
        c = _hc.compile_c(p, "go")
        case("in place: vectors, lists of them, and by the name of a type",
             set(re.findall(r"at\[\d+\]; \} m_\w+;.*// (\w+)$", c, re.M))
             == set("VMHB"), "")
        case("in place: but not one that is replaced where it is lent",
             re.search(r"typedef struct \{ L\d+ m_x; \} R\d+;   // G$", c, re.M)
             is not None, "")
        _sp.run(["gcc", "-std=gnu11", "-w", "-O1", "-fsanitize=address,"
                 "undefined", "-fno-sanitize-recover=all", "-x", "c", "-",
                 "-o", b, "-lm"], input=c, text=True, check=True)
        for x, y in ((3, -9), (-7, 2000000000)):
            o = _sp.run([b, str(x), str(y)], capture_output=True, text=True)
            say = Interp(_hc.program(p)[0], p).call("go", [x, y])
            case(f"in place: the same as interpreted, of {x} and {y}",
                 o.stdout == f"go({x}, {y}) = {say}\n", o.stdout + o.stderr)


_flat()

# ── a map's entry is a key and a number, and not the row that its proof needs
def _entries():
    src = """type V = { n: u32 }
fn go(a: %s) -> u32 uses { clock.deadline }
{ let m: map<%s, V> = []; let i = 0;
  while i < 40 invariant i <= 40, len(m) <= i decreases 40 - i
  { m = keep(m, i, V { n: i }); if i > 9 { m = forget(m, i - 9) }; i = i + 1 };
  if has(m, a) { m[a].n %% 1000 + 100 * len(m) } else { len(m) } }"""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        for k, size in (("u64", 12), ("u32", 8)):
            with open(p, "w") as f:
                f.write(src % (k, k))
            c = _hc.compile_c(p, "go")
            name = re.search(r"\} (R\d+);   // Entry@0", c)[1]
            c += f"\n_Static_assert(sizeof({name}) == {size}, \"entry\");\n"
            o = _sp.run(["gcc", "-std=gnu11", "-w", "-O1", "-fsanitize=address,"
                         "undefined", "-fno-sanitize-recover=all", "-x", "c",
                         "-", "-o", b, "-lm"], input=c, text=True,
                        capture_output=True)
            case(f"a map's entry, for a {k}, is {size} bytes",
                 o.returncode == 0, o.stderr[:500])
            it = Interp(_hc.program(p)[0], p)
            got = [_sp.run([b, str(a)], capture_output=True, text=True).stdout
                   for a in (0, 5, 35)]
            case(f"and a map of {k} is as it was", got == [
                f"go({a}) = {it.call('go', [a])}\n" for a in (0, 5, 35)], got)


_entries()

# ── which half to search next is not guessed, and the answer is the same
import bisect                                                        # noqa: E402


def _halves():
    src = """type C = { v: %s }
fn made(n: u32, by: u32) -> list<C> requires n <= 5000, by <= 9
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<C> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, C { v: len(xs) / 2 * by }) }; xs }
fn below(xs: list<C>, x: %s) -> u32 ensures result <= len(xs)
    uses { clock.deadline }
{ let lo = 0; let left = len(xs);
  while left > 0 invariant left <= len(xs), lo <= len(xs) - left
      decreases left
  { let half = %s; lo = if %s; left = left / 2 }; lo }
fn go(n: u32, by: u32) -> u32 requires n <= 5000, by <= 9
    uses { clock.deadline }
{ let xs = made(n, by); let x: u32 = 0; let h: u32 = 0;
  while x < 200 invariant x <= 200 decreases 200 - x
  { h = (h %% 65521 * 31 + below(xs, x * 113) %% 5001) %% 65521; x = x + 1 };
  h }"""
    rest = "left - left / 2"
    for label, ty, half, pick, want in (
            ("below", "u32", rest,
             "xs[lo + half - 1].v < x { lo + half } else { lo }", 1),
            ("the other way up", "u32", rest,
             "xs[lo + half - 1].v >= x { lo } else { half + lo }", 1),
            ("in 64 bits", "u64", rest,
             "x > xs[half + lo - 1].v { lo + half } else { lo }", 1),
            ("not by halves", "u32", "left - left / 3",
             "xs[lo + half - 1].v < x { lo + half } else { lo }", 0),
            ("not where it looked", "u32", rest,
             "xs[lo].v < x { lo + half } else { lo }", 0),
            ("two looks", "u32", rest,
             "xs[lo + half - 1].v < x && xs[lo].v < x { lo + half } "
             "else { lo }", 0),
            ("another start", "u32", rest,
             "xs[lo + half - 1].v < x { left - half } else { lo }", 0)):
        with _tf.TemporaryDirectory() as t:
            p = os.path.join(t, "p.hew")
            with open(p, "w") as f:
                f.write(src % (ty, ty, half, pick))
            d, c = _hewc.program(p)
            got = len(_hewc.Emitter(d, c, p).halves)
            case(f"halves: {label}", got == want, str(got))
            if not want:
                continue
            case(f"halves: {label}, proved", not [
                o for o in hewvc.verify(c) if o.result.kind != "PROVED"])
            _sp.run(_hewc.CC + ["-x", "c", "-", "-o", os.path.join(t, "p")],
                    check=True, text=True, input=_hewc.emit(d, c, p, "go"))
            wrong = ""
            for n in (0, 1, 2, 3, 4, 7, 8, 9, 255, 256, 257, 5000):
                for by in (0, 1, 9):
                    out = _sp.run([os.path.join(t, "p"), str(n), str(by)],
                                  capture_output=True, text=True)
                    xs, say = [k // 2 * by for k in range(n)], 0
                    for x in range(200):
                        say = (say % 65521 * 31 + bisect.bisect_left(
                            xs, x * 113) % 5001) % 65521
                    if n in (3, 8) and Interp(d, p).call("go", [n, by]) != say:
                        wrong += f"{n} {by}: interpreted, not {say}; "
                    if out.stdout != f"go({n}, {by}) = {say}\n":
                        wrong += f"{n} {by}: {out.stdout}{out.stderr} not {say}; "
            case(f"halves, compiled: {label}", not wrong, wrong)
    p = os.path.join(ROOT, "benchmarks/exchange/entries/hew-1/engine.hew")
    d, c = _hewc.program(p)
    got = len(_hewc.Emitter(d, c, p).halves)
    case("halves: an ordered map's two searches", got == 2, str(got))


_halves()

# ── `return` is the last thing a function does, or is refused
for _label, _want, _body in (
        ("mid-block", False, "if n == 0 { return 1 }; 2"),
        ("in a loop", False, "let i = n; while i > 0 invariant true "
         "decreases i { i = i - 1; return 1 }; 2"),
        ("in an operand", False, "1 + (if n == 0 { return 1 } else { 2 })"),
        ("in a binding", False, "let x = { return 1 }; 2"),
        ("in a one-armed `if` at the end", False, "if n == 0 { return 1 }"),
        ("last", True, "return 2"),
        ("last in both arms", True,
         "if n == 0 { return 1 } else { if n == 1 { return 2 } else { 3 } }")):
    _src = f"fn f(n: u32) -> u32 uses {{ clock.deadline }} {{ {_body} }}"
    try:
        _e = "\n".join(Checker(parse(_src, "ret.hew"), "ret.hew").check())
    except Exception as e:                                           # noqa: BLE001
        _e = f"{type(e).__name__}: {e}"
    case(f"`return` {_label} is {'accepted' if _want else 'refused'}",
         ("last thing it does" not in _e and not _e) if _want
         else "last thing it does" in _e, _e)

# ── a part of a value, without a copy of the whole
_LOOK = """type N = { n: u32 }
type Cell = { v: u32, w: u32, kids: list<N> }
type Table = { cells: list<Cell>, many: u32 }
fn none() -> Cell uses { } { let a: list<N> = []; Cell { v: 7, w: 8, kids: a } }
fn cell_at(t: &Table, i: u32) -> Cell
    uses { }
{ if i < len(t.cells) { t.cells[i] } else { none() } }
fn put_v(t: &mut Table, x: u32) -> bool
    uses { }
{ if 0 < len(t.cells) { t.cells[0].v = x; true } else { false } }
fn put_c(c: &mut Cell, x: u32) -> bool uses { } { c.v = x; true }
fn many_kids(c: &Cell) -> u32
    ensures result <= 1000
    uses { }
{ if len(c.kids) <= 1000 { len(c.kids) } else { 0 } }
fn small(n: u32) -> u32
    ensures result <= 1000
    uses { }
{ if n <= 1000 { n } else { 1000 } }
fn go(k: u32) -> u32
    uses { }
{
    let a: list<N> = [N { n: 1 }, N { n: 2 }];
    let t = Table { cells: [Cell { v: k, w: 5, kids: a }], many: 1 };
    BODY
}
"""


def _parts():
    """None, where nothing reads a list: it is left out, so a copy is cheap."""
    with _tf.TemporaryDirectory() as t:
        for what, split, body in (
                ("a field of what is looked up", None, "cell_at(t, 0).v"),
                ("a field of what is not there", None, "cell_at(t, 9).w"),
                ("a list of it", True, "small(len(cell_at(t, 0).kids))"),
                ("a name read by its fields", True,
                 "let c = cell_at(t, 0); small(c.v) + small(c.w) + small(len(c.kids))"),
                ("as it was, not as it is after a write", None,
                 "let c = cell_at(t, 0); put_v(t, 99); small(c.v)"),
                ("a name used whole", False,
                 "let c = cell_at(t, 0); small(c.v) + many_kids(c)"),
                ("a name that is written", False,
                 "let c = cell_at(t, 0); c.v = 3; small(c.v) + small(t.many)"),
                ("a name lent to be written", False,
                 "let c = cell_at(t, 0); put_c(c, 4); small(c.v)"),
                ("a name bound twice", False,
                 "let c = cell_at(t, 0); let n = small(c.v); let c = N { n: 6 }; n + small(c.n)")):
            src, p = _LOOK.replace("BODY", body), os.path.join(t, "look.hew")
            with open(p, "w") as f:
                f.write(src)
            want = Interp(parse(src, p), p).call("go", [12])
            c = _hc.compile_c(p, "go")
            with open(os.path.join(t, "look.c"), "w") as f:
                f.write(c)
            exe = os.path.join(t, "look")
            _sp.run(["cc", "-O1", "-std=gnu11", "-o", exe, f.name, "-lm"],
                    check=True, capture_output=True)
            got = _sp.run([exe, "12"], text=True, capture_output=True).stdout
            case(f"parts: {what}", got.strip() == f"go(12) = {want}"
                 and split in (None, "cell_at_of_" in c), f"{got} {want}")


_parts()
