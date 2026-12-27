"""What `std/screen` and `std/sound` hold a program to."""
import os
import tempfile

from common import case, deep_stack
import hewc
import hewvc

deep_stack()          # as it was when these ran after recurse.hew
# What `std/screen` and `std/sound` promise is all a program has to go on, so
# what matters is that a program is held to it. None of this opens a window or
# makes a noise.
_shown = """use io { Byte }
use screen { Screen, Word, Corner, screen, open, close, program, view, corners, clear, draw, show }
fn main() -> u8
    uses { screen.screen }
{
    let s = open(320, 200, false);
    let xs = [Byte { b: 1 }, Byte { b: 2 }];
    program(s, xs, 0, 1, 2);
    program(s, xs, 0, 1, 2);
    let z = Corner { a0: 0, a1: 0, a2: 0, a3: 0, b0: 0, b1: 0, b2: 0, b3: 0,
                     c0: 0, c1: 0, c2: 0, c3: 0, d0: 0, d1: 0, d2: 0, d3: 0 };
    corners(s, [z, z, z]);
    clear(s);
    draw(s, 0, 3, 0);
    show(s);
    close(s);
    0
}
"""
_heard = """use io { Byte }
use sound { Speaker, sound, speaker, silence, ahead, queue }
fn main() -> u8
    uses { sound.sound }
{
    let p = speaker(44100);
    let z = Byte { b: 0 };
    if ahead(p) < 100 { queue(p, [z, z, z, z]) } else { true };
    silence(p);
    0
}
"""


def _held(src, d):
    """What the checker says, and what does not prove."""
    p = os.path.join(d, "it.hew")
    with open(p, "w", encoding="utf-8") as f:
        f.write(src)
    decls, checker = hewc.program(p)
    if checker.errors:
        return checker.errors[0]
    bad = [f"{o.kind} {o.note}" for o in hewvc.verify(checker)
           if o.result.kind != "PROVED"]
    return bad[0] if bad else "C" if "hew_s" in hewc.emit(decls, checker, p, "main") else ""


with tempfile.TemporaryDirectory() as _t:
    case("std: a program that draws is proved, and compiled", _held(_shown, _t) == "C",
         _held(_shown, _t))
    case("std: and one that plays", _held(_heard, _t) == "C", _held(_heard, _t))
    for _label, _src, _old, _new, _says in [
            ("drawing more corners than were given", _shown, "0, 3, 0)", "0, 6, 0)", "call"),
            ("drawing part of a triangle", _shown, "0, 3, 0)", "0, 2, 0)", "call"),
            ("drawing before both programs are there", _shown,
             "    program(s, xs, 0, 1, 2);\n    let", "    let", "call"),
            ("a shader outside what was read", _shown,
             "program(s, xs, 0, 1, 2);\n    program(s, xs, 0, 1, 2)",
             "program(s, xs, 0, 1, 2);\n    program(s, xs, 0, 1, 3)", "call"),
            ("more memory than a card need have", _shown.replace("    program(s, xs, 0, 1, 2);\n    let",
             "    lent(s, xs);\n    program(s, xs, 0, 1, 2);\n    let").replace("clear, draw", "clear, memory, draw")
             + """fn lent(s: &mut Screen, xs: list<Byte>) -> bool
    ensures s.programs == old(s.programs), s.corners == old(s.corners)
    uses { screen.screen }
{ if len(xs) >= 1 && len(xs) <= 67108864 { memory(s, xs) } else { true } }
""", "len(xs) <= 67108864", "len(xs) <= 67108865", "call"),
            ("showing a picture after closing", _shown, "    show(s);\n    close(s);",
             "    close(s);\n    show(s);", "was moved"),
            ("writing past what the card was given", _shown.replace("    program(s, xs, 0, 1, 2);\n    let",
             "    memory(s, xs);\n    patch(s, 1, [Byte { b: 3 }]);\n    program(s, xs, 0, 1, 2);\n    let").replace(
             "clear, draw", "clear, memory, patch, draw"), "patch(s, 1,", "patch(s, 2,", "call"),
            ("reading more of the picture than there is", _shown.replace("    show(s);", "    let got: list<Byte> = [];\n    pixels(s, 320, 200, got);\n    show(s);").replace(
             "clear, draw", "clear, pixels, draw"), "320, 200, got", "321, 200, got", "call"),
            ("a window left open", _shown, "    show(s);\n    close(s);", "    show(s);", "without consuming"),
            ("half a frame", _heard, "[z, z, z, z]", "[z, z]", "call"),
            ("a rate no speaker has", _heard, "44100", "4410", "call"),
            ("a speaker left on", _heard, "    silence(p);\n", "", "without consuming")]:
        _got = _held(_src.replace(_old, _new), _t)
        case(f"std: refused, {_label}",
             _src.count(_old) == 1 and _held(_src, _t) == "C" and _got not in ("C", "") and _says in _got, _got)
