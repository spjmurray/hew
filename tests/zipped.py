#!/usr/bin/env python3
"""Reading zip: `std/file.hew`'s reading, `std/inflate.hew` and `std/zip.hew`,
against Python's zlib and zipfile.

    python3 tests/zipped.py [ROUNDS] [SEED]

Streams and archives that are made here and sound, ones made to be refused, and
ones that are flipped, cut and spliced at random. What hew makes of each is
compared with what zlib makes of it. The compiled drivers are built with the
address and undefined-behaviour sanitisers, and some of it is run interpreted as
well. The suite does a few rounds; ask for more.
"""
import io
import os
import random
import struct
import subprocess
import sys
import tempfile
import warnings
import zipfile
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                        # noqa: E402

HEW = os.path.join(ROOT, "interpreter", "hew.py")

INFLATED = ["Done", "Truncated", "BadBlock", "BadStored", "BadLengths",
            "BadSymbol", "BadDistance", "TooLong", "TooShort"]
ZIPPED = ["Fine", "Unreadable", "NotZip", "Zip64", "Spanned", "Encrypted",
          "Method", "BadDirectory", "BadLocal", "BadCrc", "TooBig"]


def arms(names):
    return "".join(f"        {n} => {i},\n" for i, n in enumerate(names))


# Streams in, verdicts out: for each, the size asked for, a length and that many
# bytes; back, how, how much was used, how much came out and what did.
INFLATE = """use io { Byte, write }
use bytes { read_all, inside, le32, put_byte, put_le32 }
use inflate { Work, Inflated, work, inflate }

fn code(how: Inflated) -> u8
    uses { }
{
    match how {
""" + arms(INFLATED) + """    }
}

fn main() -> u8
    uses { io.read, io.write, clock.deadline }
{
    let input = read_all();
    let n = len(input.bytes);
    if !input.whole || n > 4294000000 { 1 } else {
        let w = work();
        let at: u32 = 0;
        let ok = true;
        while ok && inside(at, 8, n)
            invariant at <= n,
                      n == len(input.bytes),
                      n <= 4294000000,
                      len(w.lit) == 2560,
                      len(w.dist) == 768,
                      len(w.small) == 128,
                      len(w.lens) == 320,
                      len(w.order) == 320,
                      len(w.tally) == 16
            decreases if ok { n - at + 1 } else { 0 }
        {
            let size = le32(input.bytes, at);
            let packed = le32(input.bytes, at + 4);
            if inside(at + 8, packed, n) && size <= 100000000 {
                // Something there already, which no match may reach.
                let got: list<Byte> = [];
                got = append(got, Byte { b: 7 });
                let r = inflate(w, input.bytes, at + 8, at + 8 + packed, got,
                                size);
                let head: list<Byte> = [];
                put_byte(head, code(r.how));
                put_le32(head, r.used);
                put_le32(head, len(got));
                write(head, 0, len(head));
                write(got, 0, len(got));
                at = at + 8 + packed;
                true
            } else {
                ok = false;
                true
            }
        };
        0
    }
}
"""

# Paths in, each with its length first. Back for each, how its directory is and
# how many entries, and for each of those how it came out, its name and its
# bytes.
ZIP = """use io { Byte, write }
use bytes { read_all, inside, le32, put_byte, put_le32, crc_tables, Crc }
use file { Source, read_from, finish }
use inflate { Work, work }
use zip { Archive, Zipped, directory, extract, name_of, zipped }

fn code(how: Zipped) -> u8
    uses { }
{
    match how {
""" + "".join(f"        {n} => {i},\n" for i, n in enumerate(ZIPPED)) + """        BadData(why) => 100,
    }
}

fn show(path: list<Byte>, w: &mut Work, t: Crc) -> bool
    requires len(w.lit) == 2560,
             len(w.dist) == 768,
             len(w.small) == 128,
             len(w.lens) == 320,
             len(w.order) == 320,
             len(w.tally) == 16
    ensures  len(w.lit) == 2560,
             len(w.dist) == 768,
             len(w.small) == 128,
             len(w.lens) == 320,
             len(w.order) == 320,
             len(w.tally) == 16
    uses     { file.read, io.write, clock.deadline }
{
    let f = read_from(path);
    let a = directory(f);
    let head: list<Byte> = [];
    put_byte(head, code(a.how));
    let many: u32 = 0;
    if zipped(a.how) { many = len(a.entries); true };
    put_le32(head, many);
    write(head, 0, len(head));
    let i: u32 = 0;
    while i < many
        invariant i <= many,
                  many <= len(a.entries),
                  len(w.lit) == 2560,
                  len(w.dist) == 768,
                  len(w.small) == 128,
                  len(w.lens) == 320,
                  len(w.order) == 320,
                  len(w.tally) == 16
        decreases many - i
    {
        let got: list<Byte> = [];
        let how = extract(f, a, i, w, t, got);
        let name: list<Byte> = [];
        name_of(a, i, name);
        let line: list<Byte> = [];
        put_byte(line, code(how));
        put_le32(line, len(name));
        write(line, 0, len(line));
        write(name, 0, len(name));
        let after: list<Byte> = [];
        let size: u32 = 0;
        if zipped(how) { size = len(got); true };
        put_le32(after, size);
        write(after, 0, len(after));
        write(got, 0, size);
        i = i + 1
    };
    finish(f);
    true
}

fn main() -> u8
    uses { file.read, io.read, io.write, clock.deadline }
{
    let input = read_all();
    let n = len(input.bytes);
    if !input.whole || n > 1000000 { 1 } else {
        let w = work();
        let t = crc_tables();
        let at: u32 = 0;
        let ok = true;
        while ok && inside(at, 4, n)
            invariant at <= n,
                      n == len(input.bytes),
                      n <= 1000000,
                      len(w.lit) == 2560,
                      len(w.dist) == 768,
                      len(w.small) == 128,
                      len(w.lens) == 320,
                      len(w.order) == 320,
                      len(w.tally) == 16
            decreases if ok { n - at + 1 } else { 0 }
        {
            let size = le32(input.bytes, at);
            if inside(at + 4, size, n) {
                let path: list<Byte> = [];
                let k: u32 = 0;
                while k < size
                    invariant k <= size,
                              at + 4 <= len(input.bytes),
                              size <= len(input.bytes) - (at + 4),
                              len(input.bytes) == n,
                              len(path) == k
                    decreases size - k
                {
                    path = append(path, input.bytes[at + 4 + k]);
                    k = k + 1
                };
                show(path, w, t);
                at = at + 4 + size;
                true
            } else {
                ok = false;
                true
            }
        };
        0
    }
}
"""

# What must be refused before it runs, and a word of why.
REFUSED = [
    ("a file left open", "consuming", """
use io { Byte }
use file { Source, read_from }
fn f(p: list<Byte>) -> bool uses { file.read } { let s = read_from(p); s.up }
"""),
    ("a descriptor made up", "library's own", """
use io { Byte }
use file { Opened, raw_read_open }
fn f(p: list<Byte>) -> u32 uses { file.read } { let o = raw_read_open(p); o.id }
"""),
    ("reading nothing at a time", "max >= 1", """
use io { Byte }
use file { Source, read_at }
fn f(s: &mut Source, x: &mut list<Byte>) -> u32 uses { file.read }
{ read_at(s, 0, x, 0) }
"""),
    ("an entry that may not be there", "len(a.entries)", """
use io { Byte }
use bytes { Crc }
use file { Source }
use inflate { Work, work }
use zip { Archive, Zipped, extract }
fn f(s: &mut Source, a: Archive, t: Crc) -> bool uses { file.read, clock.deadline }
{ let w = work(); let out: list<Byte> = []; extract(s, a, 0, w, t, out); true }
"""),
    ("a range outside the list", "len(src)", """
use io { Byte }
use inflate { work, inflate }
fn f(src: list<Byte>) -> bool uses { clock.deadline }
{ let w = work(); let out: list<Byte> = []; inflate(w, src, 0, 1, out, 1); true }
"""),
]


# ── the drivers ─────────────────────────────────────────────────────────

def build(folder, name, src, sanitise=True):
    """The C for a driver, compiled; and where its hew is."""
    path = os.path.join(folder, name + ".hew")
    with open(path, "w", encoding="utf-8") as f:
        f.write(src)
    exe = os.path.join(folder, name)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-g", "-O1"] if sanitise else []
    hewc.build(path, "main", exe, flags)
    return exe, path


def run(exe, given, interpreted=False):
    cmd = [sys.executable, HEW, "run", exe, "main"] if interpreted else [exe]
    r = subprocess.run(cmd, input=given, capture_output=True,
                       env=dict(os.environ, ASAN_OPTIONS="detect_leaks=0"))
    if r.returncode or r.stderr and not interpreted:
        raise AssertionError(f"{exe}: exit {r.returncode}: "
                             f"{r.stderr.decode(errors='replace')[-3000:]}")
    return r.stdout


def inflate_all(exe, cases, interpreted=False):
    """(data, size) each to (how, used, what came out)."""
    given = b"".join(struct.pack("<II", size, len(d)) + d for d, size in cases)
    out, at, got = run(exe, given, interpreted), 0, []
    for _ in cases:
        how, used, n = struct.unpack_from("<BII", out, at)
        at += 9
        assert out[at:at + 1] == b"\x07", "what was in the list has changed"
        got.append((INFLATED[how], used, out[at + 1:at + n]))
        at += n
    assert at == len(out)
    return got


def oracle(data, size):
    """zlib's own verdict: "Done", "Truncated" or "Bad", and if Done, how much
       of `data` it took and what came out."""
    d = zlib.decompressobj(-15)
    try:
        out = d.decompress(data, size + 1)
        if len(out) <= size and not d.eof:
            # All the input may not yet have been looked at.
            out += d.decompress(d.unconsumed_tail, size + 1 - len(out))
    except zlib.error:
        return "Bad", 0, b""
    if len(out) > size:
        return "Bad", 0, b""
    if not d.eof:
        return "Truncated", 0, b""
    if len(out) < size:
        return "Bad", 0, b""
    return "Done", len(data) - len(d.unused_data), out


def differs(case, got):
    """What is wrong with `got` for `case`, or None."""
    data, size = case
    want, used, out = oracle(data, size)
    how, mine, made = got
    if (want == "Done") != (how == "Done"):
        return f"zlib says {want}, hew {how}"
    if want == "Truncated" and how != "Truncated":
        return f"zlib wants more, hew says {how}"
    if how == "Done" and (mine != used or made != out):
        return f"used {mine} for {used}, {len(made)} bytes out for {len(out)}"
    if len(made) > size:
        return "more came out than was asked for"
    return None


# ── streams ─────────────────────────────────────────────────────────────

def raw(data, level=6, strategy=0, flushes=0):
    c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
    out = b""
    if flushes:
        step = max(1, len(data) // flushes)
        for i in range(0, len(data), step):
            out += c.compress(data[i:i + step])
            out += c.flush(zlib.Z_SYNC_FLUSH if i & 1 else zlib.Z_FULL_FLUSH)
    else:
        out = c.compress(data)
    return out + c.flush()


def datas(r, big=True):
    """Things to compress, of every sort."""
    words = [r.randbytes(r.randrange(1, 12)) for _ in range(40)]
    text = b"".join(r.choice(words) for _ in range(6000 if big else 40))
    far = r.randbytes(300)
    out = [b"", b"a", b"ab" * 4, text, r.randbytes(3000 if big else 60)]
    # Matches that overlap what they make, at every near distance.
    out += [(r.randbytes(d) * 700)[:r.randrange(d, 600 if big else 90)]
            for d in range(1, 18)]
    out += [b"z" * 1000, b"q" * (70000 if big else 300)]
    if big:
        # A match from as far back as there can be, and one short of it.
        for gap in (32768, 32767, 32769):
            out.append(far + r.randbytes(gap - 300) + far)
        out.append(r.randbytes(200000))         # several stored blocks
    return out


def sound(r, big=True):
    """Streams that are as they should be: (data, size) and what of."""
    cases = []
    for d in datas(r, big):
        for level in range(10) if big else (0, 1, 9):
            cases.append((raw(d, level), len(d)))
        for strategy in (zlib.Z_FIXED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE):
            cases.append((raw(d, 6, strategy), len(d)))
        cases.append((raw(d, 6, 0, 5), len(d)))
    return cases


class Bits:
    """A stream written bit by bit, to make what no compressor will."""

    def __init__(self):
        self.value, self.n = 0, 0

    def put(self, value, n):
        self.value |= value << self.n
        self.n += n
        return self

    def code(self, value, n):
        """A Huffman code, which goes in from its top bit."""
        return self.put(int(format(value, f"0{n}b")[::-1], 2), n)

    def done(self):
        return self.value.to_bytes((self.n + 7) // 8, "little")


ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def canonical(lengths):
    """Each symbol's code and its length."""
    code, out = 0, {}
    for n in range(1, 16):
        for s, have in enumerate(lengths):
            if have == n:
                out[s] = code, n
                code += 1
        code <<= 1
    return out


def dynamic(lit, dist, body=(), nlit=None, ndist=None, small=None,
            said=None):
    """A last block with codes of these lengths, then `body`: symbols, as
       ("l", symbol), ("d", symbol) or ("x", bits, how many). `said` is the
       code length symbols, if not one for each length."""
    nlit, ndist = nlit or len(lit), ndist or len(dist)
    if small is None:
        small = [4] * 16 + [0] * 3              # 0 to 15, four bits each
    b = Bits().put(1, 1).put(2, 2)
    b.put(nlit - 257, 5).put(ndist - 1, 5).put(19 - 4, 4)
    for s in ORDER:
        b.put(small[s], 3)
    codes = canonical(small)
    for s in said if said is not None else [(x,) for x in lit + dist]:
        if s[0] in codes:
            b.code(*codes[s[0]])
        for value, n in [s[1:]] if len(s) > 1 else []:
            b.put(value, n)
    tables = {"l": canonical(lit), "d": canonical(dist)}
    for what in body:
        if what[0] == "x":
            b.put(what[1], what[2])
        else:
            b.code(*tables[what[0]][what[1]])
    return b.done()


def crafted():
    """(what it is, data, size, what hew should say)."""
    def fixed(*parts):
        b = Bits().put(1, 1).put(1, 2)
        for p in parts:
            b.code(*p) if len(p) == 2 else b.put(p[0], p[1])
        return b.done()

    def L(s):
        if s < 144:
            return 48 + s, 8
        if s < 256:
            return 400 + s - 144, 9
        if s < 280:
            return s - 256, 7
        return 192 + s - 280, 8

    def D(s):
        return s, 5
    a, end = L(97), L(256)
    two = [0] * 97 + [1] + [0] * 158 + [1]      # 'a' and the end, a bit each
    both = [0] * 97 + [2] + [0] * 158 + [2, 1]  # and a length of 3
    out = [
        ("nothing at all", b"", 0, "Truncated"),
        ("a fourth kind of block", Bits().put(1, 1).put(3, 2).done(), 0,
         "BadBlock"),
        ("stored, whose lengths disagree",
         Bits().put(1, 1).done() + struct.pack("<HH", 3, 3) + b"abc", 3,
         "BadStored"),
        ("stored, cut short",
         Bits().put(1, 1).done() + struct.pack("<HH", 3, 65532) + b"ab", 3,
         "Truncated"),
        ("stored, longer than asked",
         Bits().put(1, 1).done() + struct.pack("<HH", 3, 65532) + b"abc", 2,
         "TooLong"),
        ("fixed, shorter than asked", fixed(a, end), 2, "TooShort"),
        ("fixed, longer than asked", fixed(a, a, end), 1, "TooLong"),
        ("a match longer than asked", fixed(a, L(257), D(0), end), 3,
         "TooLong"),
        ("a match before the start", fixed(L(257), D(0), end), 3,
         "BadDistance"),
        ("a match too far back", fixed(a, L(257), D(1), end), 4,
         "BadDistance"),
        ("a length that means nothing", fixed(L(286), end), 0, "BadSymbol"),
        ("a distance that means nothing", fixed(a, L(257), D(30), end), 4,
         "BadSymbol"),
        ("no end", fixed(a), 1, "Truncated"),
        ("not the last block", Bits().put(0, 1).put(1, 2).code(0, 7).done(), 0,
         "Truncated"),
        ("codes of one bit", dynamic(two, [0], [("l", 97), ("l", 256)]), 1,
         "Done"),
        ("one distance code of one bit",
         dynamic(both, [1], [("l", 97), ("l", 257), ("d", 0), ("l", 256)]), 4,
         "Done"),
        ("a distance code with nothing in it, used",
         dynamic(both, [0], [("l", 97), ("l", 257), ("x", 0, 1), ("l", 256)]),
         4, "BadSymbol"),
        ("the half of a lone code that is not there",
         dynamic(both, [1], [("l", 97), ("l", 257), ("x", 1, 1), ("l", 256)]),
         4, "BadSymbol"),
        ("more codes than there is room for",
         dynamic([1, 1] + [0] * 254 + [1], [0]), 0, "BadLengths"),
        ("codes with room left over",
         dynamic([0] * 256 + [2], [0]), 0, "BadLengths"),
        ("no code for the end", dynamic([1, 1] + [0] * 255, [0]), 0,
         "BadLengths"),
        ("287 literals", dynamic(two + [0] * 30, [0], nlit=287), 0,
         "BadLengths"),
        ("31 distances", dynamic(two, [0] * 31, ndist=31), 0, "BadLengths"),
        ("a repeat of nothing",
         dynamic(two, [0], small=[1] + [0] * 15 + [1, 0, 0],
                 said=[(16, 0, 2)]), 0, "BadLengths"),
        ("a repeat past the end",
         dynamic(two, [0], small=[1] + [0] * 17 + [1],
                 said=[(18, 127, 7)] * 2), 0, "BadLengths"),
        ("a code of code lengths with room over",
         dynamic(two, [0], small=[2] * 3 + [0] * 16), 0, "BadLengths"),
    ]
    # Codes of every length, so that all of both tables are used.
    deep = list(range(1, 15)) + [15, 15]
    lit = [0] * 286
    for s, n in zip([97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
                     257, 265, 284, 256], deep):
        lit[s] = n
    body = [("l", s) for s in range(97, 109)]
    body += [("l", 257), ("d", 0), ("l", 265), ("x", 1, 1), ("d", 5),
             ("x", 1, 1), ("l", 284), ("x", 31, 5), ("d", 1), ("l", 256)]
    data = dynamic(lit, deep, body)
    out.append(("codes up to fifteen bits", data, len(oracle(data, 600)[2])
                or len(zlib.decompressobj(-15).decompress(data)), "Done"))
    return out


def mutate(r, data, others):
    d = bytearray(data)
    for _ in range(r.choice((1, 1, 1, 2, 5))):
        k = r.randrange(6)
        at = r.randrange(len(d) + 1)
        if k == 0 and d:                        # flip a bit
            d[at % len(d)] ^= 1 << r.randrange(8)
        elif k == 1 and d:                      # or a byte
            d[at % len(d)] = r.choice((0, 1, 255, r.randrange(256)))
        elif k == 2:                            # cut the end
            del d[at:]
        elif k == 3:                            # cut a piece
            del d[at:at + r.randrange(1, 40)]
        elif k == 4:                            # splice
            o = r.choice(others)
            i = r.randrange(len(o) + 1)
            d[at:at + r.randrange(40)] = o[i:i + r.randrange(1, 80)]
        else:                                   # put something in
            d[at:at] = r.randbytes(r.randrange(1, 6))
    return bytes(d)


def mutated(r, n):
    seeds = [c for c in sound(r, big=False)]
    seeds += [(d, size) for _, d, size, _ in crafted()]
    others = [d for d, _ in seeds]
    out = []
    for _ in range(n):
        data, size = r.choice(seeds)
        size = r.choice((size, size, size, size + 1, max(0, size - 1),
                         size + 300))
        out.append((mutate(r, data, others), size))
    return out


# ── archives ────────────────────────────────────────────────────────────

def archive(r, big=True, prefix=b"", comment=b""):
    """A sound archive as zipfile writes it, and what is in it."""
    f = io.BytesIO()
    f.write(prefix)
    kept = []
    with zipfile.ZipFile(f, "a") as z:
        ds = datas(r, big)
        for i, d in enumerate(r.sample(ds, min(len(ds), 14 if big else 4))
                              + [b""]):
            name = f"dir{i % 3}/Sub/File {i}.Tga" if i % 4 else f"f{i}"
            if r.random() < .3:
                z.writestr(name, d, zipfile.ZIP_STORED)
            else:
                z.writestr(name, d, zipfile.ZIP_DEFLATED, r.randrange(10))
            kept.append((name.encode(), d))
        z.comment = comment
    return f.getvalue(), kept


def unzip_all(exe, folder, archives, interpreted=False):
    """Each to (how, [(how, name, data)])."""
    given = b""
    for i, a in enumerate(archives):
        path = os.path.join(folder, f"a{i}.zip")
        if a is not None:
            with open(path, "wb") as f:
                f.write(a)
        elif os.path.exists(path):
            os.remove(path)
        given += struct.pack("<I", len(path.encode())) + path.encode()
    out, at, got = run(exe, given, interpreted), 0, []
    names = dict(enumerate(ZIPPED)) | {100: "BadData"}

    def take(n):
        nonlocal at
        at += n
        return out[at - n:at]
    for _ in archives:
        how, count = struct.unpack("<BI", take(5))
        entries = []
        for _ in range(count):
            h, n = struct.unpack("<BI", take(5))
            name = take(n)
            size, = struct.unpack("<I", take(4))
            entries.append((names[h], name, take(size)))
        got.append((names[how], entries))
    assert at == len(out)
    return got


def patch(a, at, fmt, value):
    return a[:at] + struct.pack(fmt, value) + a[at + struct.calcsize(fmt):]


def refused_archives(r):
    """(what it is, archive, how the directory is, how the first entry is)."""
    f = io.BytesIO()
    with zipfile.ZipFile(f, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("a", b"hello hello hello")
    a = f.getvalue()
    end = a.rindex(b"PK\5\6")
    cd = a.index(b"PK\1\2")
    data = 30 + 1
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w", zipfile.ZIP_BZIP2) as z:
        z.writestr("a", b"hello")
    return [
        ("no file", None, "Unreadable", None),
        ("an empty file", b"", "NotZip", None),
        ("not an archive", r.randbytes(100000), "NotZip", None),
        ("cut before its end", a[:end + 21], "NotZip", None),
        ("encrypted", patch(a, cd + 8, "<H", 1), "Fine", "Encrypted"),
        ("another method", b.getvalue(), "Fine", "Method"),
        ("zip64, by its count", patch(patch(a, end + 8, "<H", 65535),
                                      end + 10, "<H", 65535), "Zip64", None),
        ("zip64, by a size", patch(a, cd + 24, "<I", 0xFFFFFFFF), "Zip64",
         None),
        ("zip64, by its locator",
         a[:end] + b"PK\6\7" + bytes(16) + a[end:], "Zip64", None),
        ("a second disk", patch(a, end + 4, "<H", 1), "Spanned", None),
        ("an entry on another disk", patch(a, cd + 34, "<H", 1), "Spanned",
         None),
        ("one entry more than there is",
         patch(patch(a, end + 8, "<H", 2), end + 10, "<H", 2),
         "BadDirectory", None),
        ("one fewer", patch(patch(a, end + 8, "<H", 0), end + 10, "<H", 0),
         "BadDirectory", None),
        ("a directory longer than the file", patch(a, end + 12, "<I", 10000),
         "BadDirectory", None),
        ("a local header that is not one", patch(a, 0, "<I", 0), "Fine",
         "BadLocal"),
        ("a local name that differs", patch(a, 30, "<B", 98), "Fine",
         "BadLocal"),
        ("an offset past the end", patch(a, cd + 42, "<I", 100000), "Fine",
         "BadLocal"),
        ("more packed than there is", patch(a, cd + 20, "<I", 100000), "Fine",
         "BadLocal"),
        ("a wrong CRC", patch(a, cd + 16, "<I", 1), "Fine", "BadCrc"),
        ("a size too small", patch(a, cd + 24, "<I", 5), "Fine", "BadData"),
        ("a size too large", patch(a, cd + 24, "<I", 50), "Fine", "BadData"),
        ("a size beyond reason", patch(a, cd + 24, "<I", 0xFFFFFFFE), "Fine",
         "BadData"),
        ("more packed than a list holds",
         patch(a, cd + 20, "<I", 0xFFFFFFF0), "Fine", "TooBig"),
        ("data that is not DEFLATE", patch(a, data, "<B", 7), "Fine",
         "BadData"),
    ]


def zip_differs(a, got):
    """What hew gave that zipfile does not."""
    how, entries = got
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            z = zipfile.ZipFile(io.BytesIO(a))
            infos = z.infolist()
    except Exception:                           # noqa: BLE001
        return None         # nothing to compare: hew need only have survived
    if how != "Fine" or len(entries) != len(infos):
        return None
    for (h, name, data), info in zip(entries, infos):
        if h != "Fine":
            continue
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                want = z.read(info)
        except Exception:                       # noqa: BLE001
            continue
        if want != data:
            return f"{name}: {len(data)} bytes for {len(want)}"
    return None


# ── the lot ─────────────────────────────────────────────────────────────

def check(case, rounds=1, seed=0):
    r = random.Random(seed)
    for name in ("file", "bytes", "inflate", "zip"):
        p = subprocess.run([sys.executable, HEW, "check",
                            os.path.join(ROOT, "std", name + ".hew")],
                           capture_output=True, text=True)
        case(f"std/{name}.hew is proved", p.returncode == 0, p.stdout[-2000:])
    with tempfile.TemporaryDirectory() as d:
        for what, word, src in REFUSED:
            path = os.path.join(d, "r.hew")
            with open(path, "w", encoding="utf-8") as f:
                f.write(src)
            p = subprocess.run([sys.executable, HEW, "check", path],
                               capture_output=True, text=True)
            case(f"refused: {what}", p.returncode == 1 and word in p.stdout,
                 p.stdout[-2000:])
        inf, inf_src = build(d, "inflating", INFLATE)
        unz, unz_src = build(d, "unzipping", ZIP)

        def agree(label, cases, **kw):
            got = inflate_all(inf, cases, **kw)
            bad = [(c[0].hex()[:200], c[1], x) for c, g in zip(cases, got)
                   if (x := differs(c, g))]
            case(f"{label}: {len(cases)} streams as zlib has them", not bad,
                 f"{len(bad)} differ, the first {bad[:3]}")
            return got

        agree("sound", sound(r))
        made = crafted()
        got = agree("made by hand", [(c, n) for _, c, n, _ in made])
        for (what, _, _, want), (how, _, _) in zip(made, got):
            case(f"a stream with {what} is {want}", how == want, how)
        for i in range(rounds):
            agree(f"mangled, round {i}", mutated(r, 4000))

        # Interpreted, a list that is built one at a time is copied each time,
        # so the tables take seconds to make: these are few.
        few = [(c, n) for _, c, n, _ in crafted()] + mutated(r, 8) \
            + r.sample(sound(r, big=False), 8)
        a, b = inflate_all(inf, few), inflate_all(inf_src, few,
                                                  interpreted=True)
        case(f"{len(few)} streams, interpreted as compiled", a == b,
             str([(x[0], y[0]) for x, y in zip(a, b) if x != y][:3]))

        made = [archive(r), archive(r, prefix=b"#!/bin/sh\n" * 50),
                archive(r, comment=b"PK and a comment " * 100),
                archive(r, big=False)]
        empty = io.BytesIO()
        zipfile.ZipFile(empty, "w").close()
        made.append((empty.getvalue(), []))
        got = unzip_all(unz, d, [a for a, _ in made])
        for i, ((_, kept), (how, entries)) in enumerate(zip(made, got)):
            want = [("Fine", n, data) for n, data in kept]
            case(f"archive {i} is read as it was written",
                 how == "Fine" and entries == want,
                 f"{how}: {[e[:2] for e in entries]}")
        bad = refused_archives(r)
        got = unzip_all(unz, d, [a for _, a, _, _ in bad])
        for (what, _, want, first), (how, entries) in zip(bad, got):
            case(f"an archive with {what} is refused",
                 how == want and (first is None or entries[0][0] == first),
                 f"{how}, {[e[0] for e in entries]}")

        seeds = [archive(r, big=False)[0] for _ in range(6)]
        for i in range(rounds):
            these = [mutate(r, r.choice(seeds), seeds) for _ in range(600)]
            got = unzip_all(unz, d, these)
            wrong = [x for a, g in zip(these, got) if (x := zip_differs(a, g))]
            fine = sum(h == "Fine" for _, es in got for h, _, _ in es)
            case(f"mangled archives, round {i}: {len(these)}, {fine} entries "
                 f"still read", not wrong, str(wrong[:3]))

        small = [archive(r, big=False)[0]] \
            + [a for what, a, _, _ in bad if what != "not an archive"] \
            + [mutate(r, seeds[0], seeds) for _ in range(3)]
        a, b = unzip_all(unz, d, small), unzip_all(unz_src, d, small,
                                                   interpreted=True)
        case(f"{len(small)} archives, interpreted as compiled", a == b,
             str([(x[0], y[0]) for x, y in zip(a, b) if x != y][:3]))


def main(argv):
    rounds = int(argv[1]) if len(argv) > 1 else 10
    seed = int(argv[2]) if len(argv) > 2 else 0
    failed = []

    def case(name, ok, detail=""):
        print(f"  {'ok  ' if ok else 'FAIL'} {name}", flush=True)
        if not ok:
            print(f"       {detail}")
            failed.append(name)
    check(case, rounds, seed)
    print(f"{len(failed)} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
