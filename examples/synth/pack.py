#!/usr/bin/env python3
"""Frame a MIDI and a SoundFont into the one stream hew reads.

`std/io` reads standard input and nothing else, so two files become one:

    HSY1 | midi length, 4 bytes LE | the MIDI | the SoundFont

    python3 examples/synth/pack.py song.mid bank.sf2 > stream.bin
    ./hewsynth < stream.bin > out.pcm

Nothing here parses either file — that is the hew program's job, and the
point of the exercise. This only concatenates.
"""

import os
import sys


def main(argv):
    if len(argv) != 3:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    midi, sf2 = argv[1], argv[2]
    with open(midi, "rb") as f:
        m = f.read()
    if len(m) > 0xFFFFFFFF:
        print("midi too long", file=sys.stderr)
        return 1

    out = sys.stdout.buffer
    out.write(b"HSY1")
    out.write(len(m).to_bytes(4, "little"))
    out.write(m)
    with open(sf2, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            out.write(chunk)
    out.flush()
    print(f"packed {len(m)} bytes of MIDI + {os.path.getsize(sf2)} of SoundFont",
          file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
