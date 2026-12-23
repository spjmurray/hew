#!/usr/bin/env python3
"""Frame a MIDI, an SFZ instrument and its samples into one stream.

`std/io` reads standard input and nothing else, so everything the
renderer needs arrives as one byte stream:

    "HSZ1"
    midi length, 4 bytes LE | the MIDI
    sfz  length, 4 bytes LE | the SFZ text, includes already inlined
    file count,  4 bytes LE
    per file: name length 2 | name | data length 4 | data
    then every file's bytes, in order

What this does and does not do matters. It inlines `#include`, which is
textual substitution, and it converts FLAC to WAV, which is a decoder
nobody wants written twice. It does NOT read a region, resolve an
opcode, work out which sample a note wants, or touch a sample frame.
Every one of those is the hew program's job, and they are the part
worth proving.

    python3 examples/synth/sfzpack.py song.mid inst.sfz > stream.bin
"""

import os
import re
import subprocess
import sys

INCLUDE = re.compile(r'^\s*#include\s+"([^"]+)"', re.M)
SAMPLE = re.compile(r'sample=([^\r\n]+?)(?=\s+\w+=|\s*$)', re.M)


def inline(path, depth=0):
    """Resolve #include the way a preprocessor would: textually."""
    if depth > 16:
        raise RuntimeError(f"#include nested too deep at {path}")
    with open(path, "r", errors="replace") as f:
        text = f.read()
    base = os.path.dirname(path)

    def sub(m):
        inc = os.path.join(base, m.group(1).replace("\\", "/"))
        if not os.path.exists(inc):
            print(f"  missing include: {inc}", file=sys.stderr)
            return ""
        return inline(inc, depth + 1)

    return INCLUDE.sub(sub, text)


def samples_of(text):
    """Every distinct path named by a `sample=` opcode, in order seen."""
    seen, out = set(), []
    for m in SAMPLE.finditer(text):
        p = m.group(1).strip().replace("\\", "/")
        if p and p not in seen:
            seen.add(p)
            out.append(p)
    return out


def load(root, rel, cache):
    """The bytes of one sample, as WAV. FLAC is transcoded, once."""
    full = os.path.normpath(os.path.join(root, rel))
    if full in cache:
        return cache[full]

    data = None
    if os.path.exists(full):
        if full.lower().endswith(".flac"):
            data = transcode(full)
        else:
            with open(full, "rb") as f:
                data = f.read()
    else:
        # a .wav named by the SFZ may be a .flac on disk, and the other
        # way round; libraries ship both
        stem = os.path.splitext(full)[0]
        for ext in (".wav", ".flac", ".WAV", ".FLAC"):
            if os.path.exists(stem + ext):
                data = (transcode(stem + ext) if ext.lower() == ".flac"
                        else open(stem + ext, "rb").read())
                break
    cache[full] = data
    return data


def transcode(path):
    r = subprocess.run(
        ["ffmpeg", "-v", "error", "-i", path, "-f", "wav", "-c:a", "pcm_s16le", "-"],
        capture_output=True)
    if r.returncode != 0:
        print(f"  ffmpeg failed on {path}", file=sys.stderr)
        return None
    return r.stdout


def main(argv):
    if len(argv) != 3:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    midi_path, sfz_path = argv[1], argv[2]

    with open(midi_path, "rb") as f:
        midi = f.read()

    text = inline(sfz_path)
    root = os.path.dirname(sfz_path)
    names = samples_of(text)
    print(f"sfz: {len(text)} bytes, {text.count('<region>')} regions, "
          f"{len(names)} distinct samples", file=sys.stderr)

    cache, blobs, missing = {}, [], 0
    for rel in names:
        data = load(root, rel, cache)
        if data is None:
            missing += 1
            data = b""
        blobs.append((rel, data))
    if missing:
        print(f"  {missing} samples could not be read", file=sys.stderr)

    out = sys.stdout.buffer
    out.write(b"HSZ1")
    out.write(len(midi).to_bytes(4, "little"))
    out.write(midi)
    enc = text.encode("utf-8", "replace")
    out.write(len(enc).to_bytes(4, "little"))
    out.write(enc)
    out.write(len(blobs).to_bytes(4, "little"))
    for name, data in blobs:
        nb = name.encode("utf-8", "replace")
        out.write(len(nb).to_bytes(2, "little"))
        out.write(nb)
        out.write(len(data).to_bytes(4, "little"))
    total = 0
    for _, data in blobs:
        out.write(data)
        total += len(data)
    out.flush()
    print(f"packed {len(midi)} MIDI + {len(enc)} SFZ + "
          f"{total:,} bytes of audio", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
