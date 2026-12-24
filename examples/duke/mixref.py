"""chain.py and grabbag.py as a machine that cannot see the future would run
them, a strip for each family of instrument.

What differs from the original, and why:

  - `filtfilt` runs every filter forwards and then backwards. Here each runs
    forwards twice: the same loudness at every frequency, a different phase.
  - The compressor's makeup and the bus gain were measured from the whole
    track. Here they are constants, measured from all seven songs.
"""
import os
import sys

import numpy as np
from scipy import signal

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dspcheck import (bell, compress, highpass, lowpass, place, pole,  # noqa
                      repeat, saturate, shelf, transient, widen, follow)

EQ = {
    "bass": [highpass(45), lowpass(5500), bell(80, 3.5, .9)],
    "guitar": [highpass(95), bell(330, -4.5, 1.1), bell(1100, -2, 1.4),
               bell(2900, 4, .9), shelf(7000, -4)],
    "drums": [bell(65, 5, 1), bell(240, -3, 1.2), bell(3800, 3.5, .8),
              shelf(9000, 2.5)],
    "lead": [highpass(140), bell(2400, 2.5, 1)],
    "bell": [highpass(200), shelf(6000, 2)],
    "brass": [highpass(70)],
    "other": [highpass(160), bell(1800, 3, 1)],
    "bus": [bell(120, 1.5, .7), shelf(11000, 2), highpass(28)],
}
ROLES = ["bass", "guitar", "drums", "lead", "bell", "brass", "other"]
SEND = dict(bass=.03, guitar=.10, drums=.14, lead=.16, bell=.30, brass=.08, other=.14)
GAIN = dict(bass=1.25, guitar=.9, drums=.95, lead=.63, bell=.7, brass=.8, other=.75)
# Decibels: 0.6 of the most each compressor pulls down in a song, as chain.py
# has it, and the median of that over the seven.
MAKEUP = dict(bass=11.3, guitar=6.7, drums=24.8, bus=7.7)
# What turns the loudest sample of GRABBAG's bus into 0.92.
LEVEL = -17.4


def eq(x, role, only=None):
    for f in EQ[role][only] if only else EQ[role]:
        x = signal.lfilter(*f, signal.lfilter(*f, x, axis=0), axis=0)
    return x


def reduction(x, thresh, ratio, attack, release):
    env = np.maximum(follow(x, attack), follow(x, release))
    return (max(20 * np.log10(max(env.max(), 1e-9)) - thresh, 0)) * (1 - 1 / ratio)


def strip(x, role, seen=None):
    """`seen`, if given, collects how far each compressor pulled down."""
    def comp(x, *how):
        if seen is not None:
            seen.append((role, reduction(x, *how)))
        return compress(x, *how, MAKEUP[role])
    if role == "drums":
        x = transient(x, 1.8)
    x = eq(x, role)
    if role == "bass":
        x = saturate(comp(x, -24, 5, .004, .09), 2.2, .55)
    if role == "guitar":
        x = comp(saturate(x, 2.6, .7), -20, 3.5, .008, .14)
    if role == "drums":
        x = x + .45 * comp(x, -32, 8, .001, .08)
    if role == "lead":
        x = repeat(widen(saturate(x, 1.5, .35), 1.5), 11245, .3, .14)
    if role == "brass":
        x = saturate(x, 1.8, .4)
    if role == "other":
        x = widen(x, 1.3)
    return x * GAIN[role]


def bus(x, seen=None):
    if seen is not None:
        seen.append(("bus", reduction(x, -14, 2.2, .02, .25)))
    x = widen(compress(x, -14, 2.2, .02, .25, MAKEUP["bus"]), 1.22)
    return eq(saturate(eq(x, "bus", slice(0, 2)), 1.25, .3), "bus", slice(2, 3))


def constants():
    """strip.hew's numbers, as the hew that says them."""
    from dspcheck import literal
    q = lambda v: round(v * 2 ** 24)
    db = lambda v: round(v / (20 * np.log10(2)) * 65536)
    for role in [*ROLES, "bus"]:
        print(f"// {role}")
        for f in EQ[role]:
            print(literal(f))
    print("echo", literal(lowpass(3500)))
    for role, th, ratio, a, r in (("bass", -24, 5, .004, .09), ("guitar", -20, 3.5, .008, .14),
                                  ("drums", -32, 8, .001, .08), ("bus", -14, 2.2, .02, .25)):
        print(role, f"Comp {{ thresh: Level({db(th)}), slope: {round((1 - 1 / ratio) * 65536)},\n"
              f"       attack: Rate({q(pole(a))}), release: Rate({q(pole(r))}),\n"
              f"       makeup: Level({db(MAKEUP[role])}) }}")
    for role, d, w in (("bass", 2.2, .55), ("guitar", 2.6, .7), ("lead", 1.5, .35),
                       ("brass", 1.8, .4), ("bus", 1.25, .3)):
        print(role, f"Drive {{ drive: Q24({q(d)}), lift: Q24({q(1 / np.tanh(d))}),\n"
              f"        wet: Q24({q(w)}), dry: Q24({q(1 - w)}) }}")
    for r in ROLES:
        print(r, "gain", q(GAIN[r]), "send", q(SEND[r]))
    for p in (-.78, .78, -.4, .4):
        a = (p + 1) * np.pi / 4
        print("pan", p, q(np.cos(a) * 2 ** .5), q(np.sin(a) * 2 ** .5))
    print("level", q(10 ** (LEVEL / 20)), "ceiling", q(.965))


if __name__ == "__main__":
    constants()
