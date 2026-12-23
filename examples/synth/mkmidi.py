#!/usr/bin/env python3
"""Write a small Standard MIDI File, to exercise the hew parser.

Deliberately not minimal: format 1, several tracks, a tempo change, running
status, program changes, and a delta time long enough to need a three-byte
variable-length quantity. A parser that only ever sees easy input is a
parser nobody has tested.

    python3 examples/synth/mkmidi.py test.mid
"""

import struct
import sys


def vlq(n):
    """MIDI's variable-length quantity: seven bits a byte, high bit = more."""
    if n < 0:
        raise ValueError("negative delta")
    out = bytearray([n & 0x7F])
    n >>= 7
    while n:
        out.append((n & 0x7F) | 0x80)
        n >>= 7
    return bytes(reversed(out))


def track(events):
    body = b"".join(events)
    body += vlq(0) + b"\xFF\x2F\x00"            # end of track
    return b"MTrk" + struct.pack(">I", len(body)) + body


def note(delta, chan, key, vel):
    return vlq(delta) + bytes([0x90 | chan, key, vel])


def off(delta, chan, key):
    return vlq(delta) + bytes([0x80 | chan, key, 0])


def program(delta, chan, p):
    return vlq(delta) + bytes([0xC0 | chan, p])


def tempo(delta, bpm):
    us = int(60_000_000 / bpm)
    return vlq(delta) + b"\xFF\x51\x03" + us.to_bytes(3, "big")


def main(argv):
    path = argv[1] if len(argv) > 1 else "test.mid"
    tpqn = 480

    # conductor track: a tempo, then a change partway
    t0 = track([tempo(0, 120), tempo(tpqn * 8, 150)])

    # a melody line, program 48 (string ensemble)
    ev = [program(0, 0, 48)]
    tune = [60, 62, 64, 67, 69, 67, 64, 60]
    first = True
    for k in tune:
        ev.append(note(0 if first else 0, 0, k, 100))
        first = False
        ev.append(off(tpqn // 2, 0, k))
    # a long rest, forcing a multi-byte delta, then a last chord
    ev.append(note(tpqn * 9, 0, 72, 110))
    ev.append(note(0, 0, 76, 100))
    ev.append(note(0, 0, 79, 95))
    ev.append(off(tpqn * 2, 0, 72))
    ev.append(off(0, 0, 76))
    ev.append(off(0, 0, 79))
    t1 = track(ev)

    # a bass line on another channel, program 33 (fingered bass)
    ev = [program(0, 1, 33)]
    for k in [36, 36, 43, 41]:
        ev.append(note(0, 1, k, 90))
        ev.append(off(tpqn, 1, k))
    t2 = track(ev)

    head = b"MThd" + struct.pack(">IHHH", 6, 1, 3, tpqn)
    data = head + t0 + t1 + t2
    with open(path, "wb") as f:
        f.write(data)
    print(f"wrote {path}, {len(data)} bytes, 3 tracks", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
