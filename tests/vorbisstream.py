"""A tiny Ogg Vorbis stream made up here, and what it decodes to, worked out the
slow and plain way from the Vorbis I specification.

Stereo, blocks of 64 and 256, one coupled pair, floor 1, residue 2. What goes
into each packet is chosen by this file, so what should come out of it needs no
decoding: the inverse transform is the sum itself.
"""
import math
import random
import struct

SIZES = (64, 256)
BLOCKS = [0, 1, 1, 0, 0, 1]         # the mode of each packet: short or long
POSTS = [0, 128, 16, 48]            # where floor 1 has its posts
MULT, RANGE = 4, 64
RATIO = 16.05515649 / 255.0


class Bits:
    def __init__(self):
        self.value = self.n = 0

    def put(self, v, k):
        self.value |= (v & ((1 << k) - 1)) << self.n
        self.n += k

    def code(self, v, k):
        """A codeword: its first bit is its top one."""
        for i in range(k - 1, -1, -1):
            self.put(v >> i, 1)

    def done(self):
        return self.value.to_bytes((self.n + 7) // 8, "little")


def headers(floor_type):
    ident = b"\x01vorbis" + struct.pack("<IBIiii", 0, 2, 8000, 0, 0, 0) + bytes([0x86, 1])
    comment = b"\x03vorbis" + struct.pack("<II", 0, 0) + b"\x01"
    b = Bits()
    b.put(3 - 1, 8)
    # 0: the class of a partition; 1: the floor's posts; 2: pairs of -1 and 1.
    for dims, entries, length, lookup in ((1, 2, 1, False), (1, 128, 7, False),
                                          (2, 4, 2, True)):
        b.put(0x564342, 24)
        b.put(dims, 16)
        b.put(entries, 24)
        b.put(0, 1)                             # not ordered
        b.put(0, 1)                             # not sparse
        for _ in range(entries):
            b.put(length - 1, 5)
        b.put(1 if lookup else 0, 4)
        if lookup:
            b.put((1 << 31) | (788 << 21) | 1, 32)  # the least, -1
            b.put((788 << 21) | 2, 32)              # the step, 2
            b.put(1 - 1, 4)
            b.put(0, 1)
            b.put(0, 1)                             # the multiplicands, 0 and 1
            b.put(1, 1)
    b.put(1 - 1, 6)
    b.put(0, 16)                                # no times
    b.put(1 - 1, 6)                             # one floor
    b.put(floor_type, 16)
    b.put(1, 5)                                 # one partition
    b.put(0, 4)
    b.put(2 - 1, 3)                             # class 0: two posts
    b.put(0, 2)
    b.put(1 + 1, 8)                             # read with book 1
    b.put(MULT - 1, 2)
    b.put(7, 4)
    b.put(POSTS[2], 7)
    b.put(POSTS[3], 7)
    b.put(1 - 1, 6)                             # one residue
    b.put(2, 16)
    b.put(0, 24)
    b.put(256, 24)
    b.put(8 - 1, 24)
    b.put(2 - 1, 6)
    b.put(0, 8)
    b.put(0, 3)                                 # class 0: nothing
    b.put(0, 1)
    b.put(1, 3)                                 # class 1: one pass
    b.put(0, 1)
    b.put(2, 8)
    b.put(1 - 1, 6)                             # one mapping
    b.put(0, 16)
    b.put(0, 1)
    b.put(1, 1)                                 # coupled
    b.put(1 - 1, 8)
    b.put(0, 1)
    b.put(1, 1)
    b.put(0, 2)
    b.put(0, 8)
    b.put(0, 8)
    b.put(0, 8)
    b.put(2 - 1, 6)                             # two modes
    for long in (0, 1):
        b.put(long, 1)
        b.put(0, 16)
        b.put(0, 16)
        b.put(0, 8)
    b.put(1, 1)
    return ident, comment, b"\x05vorbis" + b.done()


def render(x0, y0, x1, y1, curve):
    """The specification's integer line."""
    dy, adx = y1 - y0, x1 - x0
    base = int(dy / adx)
    ady = abs(dy) - abs(base) * adx
    y, err = y0, 0
    for x in range(x0, min(x1, len(curve))):
        curve[x] = math.exp((y - 255) * RATIO)
        err += ady
        if err >= adx:
            err -= adx
            y += base - 1 if dy < 0 else base + 1
        else:
            y += base


def point(x0, y0, x1, y1, x):
    off = abs(y1 - y0) * (x - x0) // (x1 - x0)
    return y0 - off if y1 < y0 else y0 + off


def floor_curve(values, half):
    final = values[:2]
    used = [True, True]
    for i in range(2, len(POSTS)):
        lo = max((j for j in range(i) if POSTS[j] < POSTS[i]), key=lambda j: POSTS[j])
        hi = min((j for j in range(i) if POSTS[j] > POSTS[i]), key=lambda j: POSTS[j])
        guess = point(POSTS[lo], final[lo], POSTS[hi], final[hi], POSTS[i])
        val, high, low = values[i], RANGE - guess, guess
        room = 2 * min(high, low)
        if val:
            used[lo] = used[hi] = True
            if val >= room:
                y = val - low + guess if high > low else guess - val + high - 1
            else:
                y = guess - (val + 1) // 2 if val % 2 else guess + val // 2
        else:
            y = guess
        used.append(bool(val))
        final.append(max(0, min(RANGE - 1, y)))
    curve = [0.0] * half
    lx, ly = 0, final[0] * MULT
    for j in sorted(range(len(POSTS)), key=lambda j: POSTS[j])[1:]:
        if used[j]:
            hx, hy = POSTS[j], final[j] * MULT
            render(lx, ly, hx, hy, curve)
            lx, ly = hx, hy
    if lx < half:
        render(lx, ly, half, ly, curve)
    return curve


def window(n, prev_long, next_long):
    def slope(i, length):
        return math.sin(math.pi / 2 * math.sin((i + 0.5) / length * math.pi / 2) ** 2)
    left = (0, n // 2) if n == SIZES[0] or prev_long else (n // 4 - 16, 32)
    right = (n // 2, n // 2) if n == SIZES[0] or next_long else (3 * n // 4 - 16, 32)
    w = []
    for i in range(n):
        if i < n // 2:
            w.append(0.0 if i < left[0] else
                     slope(i - left[0], left[1]) if i < left[0] + left[1] else 1.0)
        else:
            w.append(1.0 if i < right[0] else
                     slope(right[1] - 1 - (i - right[0]), right[1])
                     if i < right[0] + right[1] else 0.0)
    return w


def packet(r, k):
    long = BLOCKS[k]
    n = SIZES[long]
    half = n // 2
    around = [BLOCKS[k - 1] if k else 0, BLOCKS[k + 1] if k + 1 < len(BLOCKS) else 0]
    b = Bits()
    b.put(0, 1)
    b.put(long, 1)
    if long:
        b.put(around[0], 1)
        b.put(around[1], 1)
    curves = []
    for _ in range(2):
        values = [r.randrange(40, 60), r.randrange(40, 60), r.randrange(12), r.randrange(12)]
        b.put(1, 1)
        b.put(values[0], 6)
        b.put(values[1], 6)
        b.code(values[2], 7)
        b.code(values[3], 7)
        curves.append(floor_curve(values, half))
    inter = [0.0] * n
    for part in range(n // 8):
        kind = r.randrange(2)
        b.code(kind, 1)
        if kind:
            for pair in range(4):
                e = r.randrange(4)
                b.code(e, 2)
                for d in range(2):
                    inter[part * 8 + pair * 2 + d] = 1.0 if (e >> d) & 1 else -1.0
    spec = [inter[0::2], inter[1::2]]
    for i in range(half):
        m, a = spec[0][i], spec[1][i]
        if m > 0:
            spec[0][i], spec[1][i] = (m, m - a) if a > 0 else (m + a, m)
        else:
            spec[0][i], spec[1][i] = (m, m + a) if a > 0 else (m - a, m)
    w = window(n, around[0], around[1])
    frames = []
    for c in range(2):
        x = [spec[c][i] * curves[c][i] for i in range(half)]
        frames.append([w[i] * sum(x[j] * math.cos(math.pi / half * (i + 0.5 + half / 2)
                                                  * (j + 0.5)) for j in range(half))
                       for i in range(n)])
    return b.done(), frames


def crc(data):
    c = 0
    for byte in data:
        c ^= byte << 24
        for _ in range(8):
            c = ((c << 1) ^ (0x04c11db7 if c & 0x80000000 else 0)) & 0xffffffff
    return c


def page(packets, flags, granule, seq):
    table = b"".join(b"\xff" * (len(p) // 255) + bytes([len(p) % 255]) for p in packets)
    head = (b"OggS\0" + bytes([flags]) + struct.pack("<qII", granule, 1, seq)
            + b"\0\0\0\0" + bytes([len(table)]) + table)
    whole = head + b"".join(packets)
    return whole[:22] + struct.pack("<I", crc(whole)) + whole[26:]


def make(floor_type=1, seed=1):
    """The stream, and its samples, left and right in turn."""
    r = random.Random(seed)
    ident, comment, setup = headers(floor_type)
    packets, pcm, last = [], [[], []], None
    for k in range(len(BLOCKS)):
        data, frames = packet(r, k)
        packets.append(data)
        n = SIZES[BLOCKS[k]]
        if last is not None:
            before = len(last[0])               # half of the block before
            for c in range(2):
                for i in range(before // 2 + n // 4):
                    v = last[c][i] if i < before else 0.0
                    j = i - (before // 2 - n // 4)
                    if j >= 0:
                        v += frames[c][j]
                    pcm[c].append(v)
        last = [f[n // 2:] for f in frames]
    size = len(pcm[0]) - 10                     # the end is cut by the last page
    stream = (page([ident], 2, 0, 0) + page([comment, setup], 0, 0, 1)
              + page(packets, 4, size, 2))
    return stream, [pcm[c][i] for i in range(size) for c in range(2)]
