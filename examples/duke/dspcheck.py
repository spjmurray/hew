#!/usr/bin/env python3
"""Each fixed-point processor against the same thing in floating point.

    python3 examples/duke/dspcheck.py ./dspcheck

What is printed is the error, in decibels below the reference: sixteen
bits are 96. The settings match the constants in dspcheck.hew. Needs numpy
and scipy. The filters are chain.py's, run forwards only: `filtfilt` needs
the future.
"""
import subprocess
import sys

import numpy as np
from scipy import signal

SR = 44100


def bell(f, db, q):
    a = 10 ** (db / 40)
    w = 2 * np.pi * f / SR
    al = np.sin(w) / (2 * q)
    return ([1 + al * a, -2 * np.cos(w), 1 - al * a],
            [1 + al / a, -2 * np.cos(w), 1 - al / a])


def shelf(f, db):
    a = 10 ** (db / 40)
    w = 2 * np.pi * f / SR
    al = np.sin(w) / 2 * np.sqrt(2)
    c, s = np.cos(w), 2 * np.sqrt(a) * al
    return ([a * ((a + 1) + (a - 1) * c + s), -2 * a * ((a - 1) + (a + 1) * c),
             a * ((a + 1) + (a - 1) * c - s)],
            [(a + 1) - (a - 1) * c + s, 2 * ((a - 1) - (a + 1) * c),
             (a + 1) - (a - 1) * c - s])


def highpass(f):
    return signal.butter(2, f / (SR / 2), "high")


def lowpass(f):
    return signal.butter(2, f / (SR / 2), "low")


def literal(ba):
    """A filter as the hew that builds it."""
    b, a = (np.array(x, float) / ba[1][0] for x in ba)
    n = [round(v * 2 ** 28) for v in (*b, a[1], a[2])]
    return "Biquad { b0: %d, b1: %d, b2: %d,\n             a1: %d, a2: %d }" \
        % tuple(n)


def pole(seconds):
    return 1 - np.exp(-1 / (seconds * SR))


def follow(x, seconds):
    k = pole(seconds)
    return signal.lfilter([k], [1, k - 1], np.abs(x).max(axis=1))


def compress(x, thresh, ratio, attack, release, makeup):
    env = np.maximum(follow(x, attack), follow(x, release))
    over = np.maximum(20 * np.log10(np.maximum(env, 1e-9)) - thresh, 0)
    return x * 10 ** ((makeup - over * (1 - 1 / ratio)) / 20)[:, None]


def saturate(x, drive, mix):
    return x * (1 - mix) + np.tanh(x * drive) / np.tanh(drive) * mix


def transient(x, amount):
    f, s = follow(x, 0.002), follow(x, 0.05)
    g = 1 + amount * np.maximum(f - s, 0) / (s + 1e-6)
    return x * np.clip(g, 0.5, 4)[:, None]


def place(x, p):
    a = (p + 1) * np.pi / 4
    m, s = x.mean(axis=1), (x[:, 0] - x[:, 1]) / 2
    return np.stack([m * np.cos(a) * 2 ** .5 + s,
                     m * np.sin(a) * 2 ** .5 - s], 1)


def widen(x, w):
    m, s = x.mean(axis=1), (x[:, 0] - x[:, 1]) / 2 * w
    return np.stack([m + s, m - s], 1)


def repeat(x, d, fb, wet):
    acc = np.zeros_like(x)
    for k in range(1, 5):
        acc[d * k:] += x[:-d * k] * fb ** (k - 1)
    return x + signal.lfilter(*lowpass(3500), acc, axis=0)[:, ::-1] * wet


def limit(x, ceiling, n=128):
    need = np.minimum(1, ceiling / np.maximum(np.abs(x).max(axis=1), 1e-9))
    pad = np.concatenate([np.ones(2 * n), need])
    want = np.lib.stride_tricks.sliding_window_view(pad, n).min(axis=1)
    g = np.convolve(want, np.ones(n) / n, "valid")[-len(x):]
    return np.vstack([np.zeros((n - 1, 2)), x[:1 - n]]) * g[:, None]


def impulse(seed, n=83790):
    """make_ir, with the generator room.hew has instead of numpy's."""
    v = np.empty(n)
    for i in range(n):
        seed = (seed * 1103515245 + 12345) % 2 ** 31
        v[i] = (seed // 1024 - 2 ** 20) * 8 / 2 ** 24
    v *= np.exp(-6 * np.arange(n) / n)
    for d, g in ((.011, .7), (.017, -.55), (.023, .45), (.031, -.35),
                 (.041, .3), (.053, -.25)):
        k = int(d * SR)
        v[k:] += v[:n - k].copy() * g * .35
    for f in (lowpass(6000), highpass(180)):
        v = signal.lfilter(*f, v)
    return v * (1 - .35 + .35 * np.linspace(1, .2, n))


def convolve(x):
    irs = [impulse(7), impulse(8)]
    size = max((h ** 2).sum() for h in irs) ** .5
    out = np.zeros_like(x)
    for c, h in enumerate(irs):
        wet = signal.fftconvolve(x[:, c], h / size)
        out[970 - 512:, c] = wet[:len(x) - 970 + 512]
    return out[:len(x) // 512 * 512]


CHECKS = [
    ("bell", lambda x: signal.lfilter(*bell(2900, 4, 0.9), x, axis=0)),
    ("high pass, 28 Hz", lambda x: signal.lfilter(*highpass(28), x, axis=0)),
    ("compressor", lambda x: compress(x, -24, 5, .004, .09, 11.52)),
    ("saturation", lambda x: saturate(x, 2.2, .55)),
    ("transients", lambda x: transient(x, 1.8)),
    ("place", lambda x: place(x, -0.78)),
    ("width", lambda x: widen(x, 1.22)),
    ("delay", lambda x: repeat(x, 11245, .3, .14)),
    ("limiter", lambda x: limit(x, .1)),
    ("room", convolve),
]


def music():
    """Struck notes over a bass, and silence, which is where filters rot."""
    t = np.arange(3 * SR) / SR
    x = np.zeros((len(t), 2))
    for i, f in enumerate((55, 110, 440, 987, 3520, 9000)):
        e = np.exp(-6 * ((t - i * .07) % .5)) * (t > i * .07)
        x[:, 0] += .16 * e * np.sin(2 * np.pi * f * t)
        x[:, 1] += .16 * e * np.sin(2 * np.pi * f * t + i)
    x[int(2.5 * SR):] = 0
    return x


def main(exe):
    x = np.round(music() * 2 ** 24)
    worst = 999
    for i, (name, f) in enumerate(CHECKS):
        out = subprocess.run([exe], input=bytes([i]) + x.astype("<i4").tobytes(),
                             capture_output=True, check=True).stdout
        got = np.frombuffer(out, "<i4").reshape(-1, 2) / 2 ** 24
        want = f(x / 2 ** 24)
        err = 10 * np.log10(np.mean(want ** 2)
                            / max(np.mean((got - want) ** 2), 1e-30))
        worst = min(worst, err)
        print(f"{name:18s} {err:6.1f} dB   dc {np.mean(got - want):+.1e}")
    return 0 if worst > 60 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
