#!/usr/bin/env python3
"""One note on each instrument, here and through FluidSynth.

    python3 examples/duke/synthcheck.py ./dry FONT.sf2 [KEY]

A level is the loudest 50 ms, in decibels against FluidSynth with the median
taken out, since the two have different ideas of full scale. A spread over
the note is what an envelope fault looks like, a difference in brightness is
a filter's, and a difference in balance is a missing side.
"""
import os
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import numpy as np

SR = 44100


def vlq(n):
    out = [n & 127]
    while n := n >> 7:
        out.append(n & 127 | 128)
    return bytes(reversed(out))


def midi(prog, chan, key, vel=100, held=960):
    e = (b"\0" + bytes([0xC0 | chan, prog]) + b"\0" + bytes([0x90 | chan, key, vel])
         + vlq(held) + bytes([0x80 | chan, key, 0]) + vlq(960) + b"\xff\x2f\0")
    return (b"MThd" + struct.pack(">IHHH", 6, 0, 1, 480)
            + b"MTrk" + struct.pack(">I", len(e)) + e)


def ours(exe, font, song):
    p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    import threading

    def feed():
        p.stdin.write(b"HSY1" + struct.pack("<I", len(song)) + song + font)
        p.stdin.close()
    threading.Thread(target=feed).start()
    out = p.stdout.read()
    if p.wait():
        raise SystemExit(f"{exe} exited {p.returncode}")
    return np.frombuffer(out, "<i4").reshape(-1, 2) / 2 ** 24


def theirs(font, song):
    with tempfile.TemporaryDirectory() as d:
        m, w = os.path.join(d, "a.mid"), os.path.join(d, "a.raw")
        open(m, "wb").write(song)
        subprocess.run(["fluidsynth", "-ni", "-q", "-R0", "-C0", "-g", "0.5",
                        "-r", str(SR), "-O", "float", "-T", "raw", "-F", w, font, m],
                       check=True, capture_output=True)
        return np.fromfile(w, "<f4").reshape(-1, 2).astype(float)


def windows(x, n=2205):
    k = len(x) // n
    return np.sqrt((x[:k * n].reshape(k, n, -1) ** 2).mean(axis=(1, 2)) + 1e-14)


def bright(x):
    s = np.abs(np.fft.rfft(x.sum(axis=1)[:SR])) ** 2
    f = np.fft.rfftfreq(min(len(x), SR), 1 / SR)
    return (s * f).sum() / (s.sum() + 1e-20)


def pitch(a, b):
    """Cents between the two, from where the spectra line up in log f."""
    n = 1 << 17
    g = np.geomspace(60, 6000, 12000)
    f = np.fft.rfftfreq(n, 1 / SR)

    def log(x):
        w = x.sum(axis=1)[4410:4410 + SR]
        s = np.abs(np.fft.rfft(w * np.hanning(len(w)), n))
        v = np.interp(g, f, s)
        return (v - v.mean()) / (v.std() + 1e-12)
    p, q = log(a), log(b)
    lags = range(-120, 121)
    c = [np.dot(p[120 + k:len(p) - 120 + k], q[120:-120]) for k in lags]
    return lags[int(np.argmax(c))] * 1200 * np.log2(100) / 12000


def compare(exe, font, blob, prog, chan, key):
    song = midi(prog, chan, key)
    a, b = ours(exe, blob, song), theirs(font, song)
    n = min(len(a), len(b))
    wa, wb = windows(a[:n]), windows(b[:n])
    if wb.max() < 1e-4 or wa.max() < 1e-4:
        return prog, chan, key, wa.max(), wb.max(), None
    level = 20 * np.log10(wa.max() / wb.max())
    loud = wb > wb.max() / 100
    curve = 20 * np.log10(wa[loud] / wb[loud]) - level
    side = lambda x: 10 * np.log10((x[:, 0] ** 2).sum() + 1e-9) \
        - 10 * np.log10((x[:, 1] ** 2).sum() + 1e-9)
    return prog, chan, key, wa.max(), wb.max(), (
        level, np.sqrt((curve ** 2).mean()), bright(a[:n]) / bright(b[:n]),
        side(a[:n]) - side(b[:n]), pitch(a[:n], b[:n]) if chan != 9 else 0.0)


def main(exe, font, key=60):
    blob = open(font, "rb").read()
    jobs = [(p, 0, int(key)) for p in range(128)] \
        + [(k, 9, d) for k in (0, 8, 16) for d in (36, 38, 42, 46, 49, 45)]
    with ThreadPoolExecutor(6) as ex:
        rows = list(ex.map(lambda j: compare(exe, font, blob, *j), jobs))
    good = [r for r in rows if r[5]]
    mid = np.median([r[5][0] for r in good])
    bad = 0
    for prog, chan, k, a, b, r in rows:
        who = f"{'kit' if chan == 9 else 'prog'} {prog:3d} key {k}"
        if r is None:
            if (a < 1e-4) != (b < 1e-4):
                bad += 1
                print(f"{who}  ours {a:.5f}  theirs {b:.5f}  SILENT")
            continue
        level, curve, br, side, cents = r
        off = [n for n, x in (("level", abs(level - mid) > 1.5),
                              ("curve", curve > 1.5),
                              ("bright", not .85 < br < 1.18),
                              ("side", abs(side) > 1), ("pitch", abs(cents) > 5))
               if x]
        if off:
            bad += 1
            print(f"{who}  level {level - mid:+5.1f}  curve {curve:4.1f}  "
                  f"bright {br:4.2f}  side {side:+5.1f}  cents {cents:+6.1f}  "
                  + " ".join(off))
    v = np.array([r[5] for r in good])
    print(f"{len(rows) - bad} of {len(rows)} agree. Middling differences: level "
          f"{np.median(abs(v[:, 0] - mid)):.2f} dB, curve {np.median(v[:, 1]):.2f} dB, "
          f"brightness {np.median(abs(v[:, 2] - 1)):.3f}, "
          f"sides {np.median(abs(v[:, 3])):.2f} dB; offset {mid:+.2f} dB")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
