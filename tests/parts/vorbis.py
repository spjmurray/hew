"""`std/vorbis.hew`: proved, a use of it accepted and one refused, and a stream
made by `tests/vorbisstream.py` decoded."""
import os
import struct
import subprocess
import sys
import tempfile

from common import ROOT, case, have_z3
import vorbisstream

HEW = os.path.join(ROOT, "interpreter", "hew.py")
HEWC = os.path.join(ROOT, "interpreter", "hewc.py")

USE = """
use io { Byte }
use vorbis { vorbis, Wave, Sound }

fn decode(src: list<Byte>, out: &mut list<Wave>) -> Sound
    uses { clock.deadline }
{
    vorbis(src, out, MOST)
}
"""

# How it went, the channels, the rate and the samples, then every sample.
DRIVE = """
use io { Byte, write }
use bytes { read_all, put_le32 }
use vorbis { vorbis, Wave, Vorbis, decoded }

fn main() -> u8
    uses { io.read, io.write, clock.deadline }
{
    let input = read_all();
    let out: list<Wave> = [];
    let got = vorbis(input.bytes, out, 100000);
    let head: list<Byte> = [];
    let how: u32 = match got.how {
        Fine => 0, NotOgg => 1, BadPage => 2, Truncated => 3, Unsupported => 4,
        BadHeader => 5, BadCodebook => 6, BadFloor => 7, BadResidue => 8,
        BadMapping => 9, BadMode => 10, TooBig => 11,
    };
    put_le32(head, how);
    put_le32(head, got.channels);
    put_le32(head, got.rate);
    put_le32(head, got.samples);
    let i: u32 = 0;
    while i < len(out) && len(head) <= 100000
        decreases len(out) - i
    {
        put_le32(head, to_bits(out[i].v));
        i = i + 1
    };
    write(head, 0, len(head));
    0
}
"""


def run(*args):
    return subprocess.run([sys.executable, *args], capture_output=True, text=True)


if have_z3():
    p = run(HEW, "check", os.path.join(ROOT, "std", "vorbis.hew"))
    case("std/vorbis.hew is proved", p.returncode == 0, p.stdout[-2000:])
    with tempfile.TemporaryDirectory() as d:
        def put(name, text):
            path = os.path.join(d, name)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            return path

        p = run(HEW, "check", put("use.hew", USE.replace("MOST", "1000000")))
        case("a use of vorbis is accepted", p.returncode == 0, p.stdout[-2000:])
        p = run(HEW, "check", put("over.hew", USE.replace("MOST", "4294967295")))
        case("asking it for more samples than it can hold is refused",
             p.returncode == 1 and "call precondition" in p.stdout, p.stdout[-2000:])

        exe = os.path.join(d, "drive")
        p = run(HEWC, put("drive.hew", DRIVE), "main", exe)
        case("the decoder compiles", p.returncode == 0, p.stdout + p.stderr)
        if p.returncode == 0:
            def decode(data):
                got = subprocess.run([exe], input=data, capture_output=True, timeout=60).stdout
                return struct.unpack("<4I", got[:16]), got[16:]

            stream, want = vorbisstream.make()
            head, body = decode(stream)
            samples = struct.unpack("<%df" % (len(body) // 4), body)[:len(want)]
            case("the made-up stream is under 2 kB", len(stream) < 2048, len(stream))
            case("and is stereo at 8000, as long as its last page says",
                 head == (0, 2, 8000, len(want) // 2), head)
            worst = max((abs(a - b) for a, b in zip(samples, want)), default=1.0)
            loud = max(map(abs, want))
            case("and its samples are those of the plain sum",
                 len(samples) == len(want) and loud > 0.01 and worst < 1e-5 * max(1.0, loud),
                 (len(samples), len(want), loud, worst))

            def refused(what, data, how):
                head, _ = decode(data)
                case(f"a stream {what} is refused", head[0] == how, head)

            refused("with a byte changed", stream[:-1] + bytes([stream[-1] ^ 1]), 2)
            refused("cut short", stream[:-7], 3)
            refused("that is not Ogg", b"not a stream of any kind at all", 1)
            refused("of floor 0", vorbisstream.make(floor_type=0)[0], 4)
