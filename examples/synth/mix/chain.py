#!/usr/bin/env python3
"""Mix and master the stems. This is the part that is not synthesis.

A General MIDI render is a dry, unmixed multitrack. Nobody releases
that. What makes a record sound like a record is everything after the
notes: EQ that carves space, compression that makes things sit still,
saturation that adds the harmonics a sampler cannot, a real stereo
image, and a bus that glues it together.
"""
import os, sys, wave
import numpy as np
from scipy import signal

SR = 44100


# ── io ────────────────────────────────────────────────────────────────
def rd(path):
    w = wave.open(path)
    ch, n = w.getnchannels(), w.getnframes()
    x = np.frombuffer(w.readframes(n), dtype='<i2').astype(np.float64) / 32768
    x = x.reshape(-1, ch)
    return x if ch == 2 else np.repeat(x, 2, axis=1)


def wr(path, x):
    x = np.clip(x, -1, 1)
    w = wave.open(path, 'wb'); w.setnchannels(2); w.setsampwidth(2); w.setframerate(SR)
    w.writeframes((x * 32767).astype('<i2').tobytes()); w.close()


# ── filters ───────────────────────────────────────────────────────────
def _ap(x, b, a):
    return signal.filtfilt(b, a, x, axis=0) if len(x) > 3 * max(len(a), len(b)) else x

def hp(x, f, order=2):
    b, a = signal.butter(order, f / (SR / 2), 'high'); return _ap(x, b, a)

def lp(x, f, order=2):
    b, a = signal.butter(order, min(f, SR / 2 * 0.98) / (SR / 2), 'low'); return _ap(x, b, a)

def peak(x, f, gain_db, q=1.0):
    """A peaking bell, the workhorse of any mix."""
    A = 10 ** (gain_db / 40); w0 = 2 * np.pi * f / SR; al = np.sin(w0) / (2 * q)
    b = [1 + al * A, -2 * np.cos(w0), 1 - al * A]
    a = [1 + al / A, -2 * np.cos(w0), 1 - al / A]
    return _ap(x, np.array(b), np.array(a))

def shelf_hi(x, f, gain_db):
    A = 10 ** (gain_db / 40); w0 = 2 * np.pi * f / SR; al = np.sin(w0) / 2 * np.sqrt(2)
    c = np.cos(w0); s = 2 * np.sqrt(A) * al
    b = [A*((A+1)+(A-1)*c+s), -2*A*((A-1)+(A+1)*c), A*((A+1)+(A-1)*c-s)]
    a = [(A+1)-(A-1)*c+s, 2*((A-1)-(A+1)*c), (A+1)-(A-1)*c-s]
    return _ap(x, np.array(b), np.array(a))


# ── dynamics ──────────────────────────────────────────────────────────
def comp(x, thresh_db=-18, ratio=4.0, attack=0.005, release=0.12, makeup=None):
    """A feed-forward compressor with a smoothed detector."""
    det = np.abs(x).max(axis=1)
    # Two one-pole followers rather than a per-sample loop: the fast one
    # catches attacks, the slow one holds the release, and the maximum
    # of the two behaves like a proper attack/release detector at a
    # fraction of the cost. Five million samples a stem makes the
    # difference between seconds and an hour.
    ca = np.exp(-1 / (attack * SR)); cr = np.exp(-1 / (release * SR))
    fast = signal.lfilter([1 - ca], [1, -ca], det)
    slow = signal.lfilter([1 - cr], [1, -cr], det)
    env = np.maximum(fast, slow)
    env_db = 20 * np.log10(np.maximum(env, 1e-9))
    over = np.maximum(env_db - thresh_db, 0)
    gain_db = -over * (1 - 1 / ratio)
    if makeup is None:
        makeup = -gain_db.min() * 0.6
    g = 10 ** ((gain_db + makeup) / 20)
    return x * g[:, None]


def sat(x, drive=1.6, mix=1.0):
    """Soft saturation: the harmonics a sampler never had."""
    y = np.tanh(x * drive) / np.tanh(drive)
    return x * (1 - mix) + y * mix


def transient(x, amount=1.5, fast=0.002, slow=0.05):
    """Emphasise attacks by the difference of two envelope followers."""
    det = np.abs(x).max(axis=1)
    f = signal.lfilter([1 - np.exp(-1/(fast*SR))], [1, -np.exp(-1/(fast*SR))], det)
    s = signal.lfilter([1 - np.exp(-1/(slow*SR))], [1, -np.exp(-1/(slow*SR))], det)
    g = 1 + amount * np.clip(f - s, 0, None) / (s + 1e-6)
    g = np.clip(g, 0.5, 4.0)
    return x * g[:, None]


# ── space ─────────────────────────────────────────────────────────────
def pan(x, p):
    """Place a STEREO stem without destroying the image it already has.

    A constant-power pan law applied to both channels of a stereo
    source collapses it toward mono — it scales the two channels
    rather than positioning the source. This keeps the stem's own
    width and shifts its centre, which is what a balance control does.
    """
    a = (p + 1) * np.pi / 4
    gl, gr = np.cos(a) * np.sqrt(2), np.sin(a) * np.sqrt(2)
    m = (x[:, 0] + x[:, 1]) / 2
    sd = (x[:, 0] - x[:, 1]) / 2
    return np.stack([m * gl + sd, m * gr - sd], 1)


def width(x, w=1.4):
    m = (x[:, 0] + x[:, 1]) / 2; s = (x[:, 0] - x[:, 1]) / 2 * w
    return np.stack([m + s, m - s], 1)


def decorrelate(x, ms=11.0, amount=0.55):
    """Widen a mono source by delaying one side a few milliseconds.

    Below about 30 ms the ear fuses the two into one image rather than
    hearing an echo, and places it by the earlier arrival. It is the
    oldest trick there is and it is why a mono stem can sit wide.
    """
    d = int(ms * SR / 1000)
    if d < 1 or d >= len(x): return x
    y = x.copy()
    y[d:, 1] = x[:-d, 1]
    # and a gentle tilt, so the two sides are not spectrally identical
    y[:, 1] = peak(y[:, 1:2], 2000, -1.5, 1.0)[:, 0]
    return x * (1 - amount) + y * amount


def make_ir(seconds=1.8, predelay=0.02, bright=0.35, seed=7):
    """A synthetic room impulse: exponentially decaying noise, rolled off.

    Convolution with this is a real reverb, not a row of comb filters,
    and it is what makes a dry multitrack sound like it was played
    somewhere.
    """
    rng = np.random.default_rng(seed)
    n = int(seconds * SR)
    t = np.arange(n) / SR
    env = np.exp(-t * (6.0 / seconds))
    ir = rng.standard_normal((n, 2)) * env[:, None]
    # early reflections, so it has a shape rather than just a tail
    for d, g in ((0.011, 0.7), (0.017, -0.55), (0.023, 0.45), (0.031, -0.35),
                 (0.041, 0.3), (0.053, -0.25)):
        k = int(d * SR)
        if k < n: ir[k:] += ir[:n-k] * g * 0.35
    b, a = signal.butter(2, 6000 / (SR/2), 'low'); ir = signal.lfilter(b, a, ir, axis=0)
    b, a = signal.butter(2, 180 / (SR/2), 'high'); ir = signal.lfilter(b, a, ir, axis=0)
    ir *= (1 - bright) + bright * np.linspace(1, 0.2, n)[:, None]
    pre = int(predelay * SR)
    ir = np.vstack([np.zeros((pre, 2)), ir])
    ir /= np.sqrt((ir ** 2).sum(axis=0)).max()
    return ir


def convolve(x, ir):
    n = len(x) + len(ir) - 1
    N = 1 << (n - 1).bit_length()
    out = np.zeros((len(x), 2))
    for c in range(2):
        X = np.fft.rfft(x[:, c], N); H = np.fft.rfft(ir[:, c], N)
        out[:, c] = np.fft.irfft(X * H, N)[:len(x)]
    return out


def delay(x, time=0.26, fb=0.33, mix=0.18):
    d = int(time * SR); y = x.copy()
    if d < 1 or d >= len(x): return x
    buf = np.zeros_like(x)
    buf[d:] = y[:-d]
    acc = buf.copy()
    for k in range(2, 5):
        s = d * k
        if s >= len(x): break
        acc[s:] += y[:-s] * (fb ** (k - 1))
    # the repeats get darker, as they would in a room
    b, a = signal.butter(2, 3500 / (SR/2), 'low'); acc = signal.lfilter(b, a, acc, axis=0)
    acc = np.stack([acc[:, 1], acc[:, 0]], 1)        # ping-pong
    return x + acc * mix


def limit(x, ceiling=0.97, lookahead=0.003):
    la = int(lookahead * SR)
    det = np.abs(x).max(axis=1)
    det = np.maximum.accumulate(det[::-1])[::-1] if False else det
    k = np.ones(la * 2 + 1) / (la * 2 + 1)
    pk = signal.lfilter(np.ones(la) / la, [1], np.pad(det, (0, la))[la:])
    env = np.maximum(det, pk)
    g = np.minimum(1.0, ceiling / np.maximum(env, 1e-9))
    g = signal.lfilter(k, [1], np.pad(g, (la, la), mode='edge'))[la:la+len(g)]
    return x * g[:, None]
