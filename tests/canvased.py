#!/usr/bin/env python3
"""The canvas: `std/canvas.hew` is a promise, and `std/canvas.c` is what keeps
it. Programs in hew draw and read the pixels back, and each is compared with
what was worked out by hand; the C is built with the address and undefined
behaviour sanitisers. And a program that leaves out any one `requires` must be
refused.

    python3 tests/canvased.py
    python3 tests/canvased.py bench      what a frame of a game costs

No window is ever shown: SDL's `offscreen` driver gives a context on the card
with no display. It needs GL 4.5 and S3TC.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                        # noqa: E402
import hewvc                                                       # noqa: E402

SANITISE = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-g"]


def quiet():
    """An environment in which nothing can reach anybody's screen."""
    e = {k: v for k, v in os.environ.items()
         if k not in ("DISPLAY", "WAYLAND_DISPLAY")}
    e["SDL_VIDEODRIVER"] = "offscreen"
    return e


# ── what every program here starts with ─────────────────────────────────

NAMES = """use canvas { Canvas, Texture, Form, Mesh, Kept, Corner, Index, Value,
    Factor, Depth, Sides, Stencil, Look, Event, canvas, open, close, program,
    level_bytes, Side, texture, send, grab, mesh, move, remake, clear, draw, show,
    pixels, event, capture, now }
use io { Byte, write }
use bytes { read_all }
"""

PRELUDE = NAMES + """
fn out(c: &mut Canvas) -> bool
    ensures c.kept == old(c.kept), c.width == old(c.width), c.height == old(c.height)
    uses { canvas.canvas, io.write, clock.deadline }
{
    let got: list<Byte> = [];
    let w = c.width;
    let h = c.height;
    pixels(c, w, h, got);
    write(got, 0, len(got));
    true
}

fn corner(x: f32, y: f32, z: f32, s: f32, t: f32, colour: u32) -> Corner uses { }
{
    Corner { x: x, y: y, z: z, w: 1.0f, s: s, t: t, nx: 0.0f, ny: 0.0f, nz: 1.0f,
             ax: 1.0f, ay: 0.0f, az: 0.0f, bx: 0.0f, by: 1.0f, bz: 0.0f,
             colour: colour }
}

// Top left, top right, bottom right, bottom left; t is 0 at the top.
fn square(x0: f32, y0: f32, x1: f32, y1: f32, z: f32, colour: u32) -> list<Corner>
    ensures len(result) == 4
    uses { }
{
    [corner(x0, y1, z, 0.0f, 0.0f, colour), corner(x1, y1, z, 1.0f, 0.0f, colour),
     corner(x1, y0, z, 1.0f, 1.0f, colour), corner(x0, y0, z, 0.0f, 1.0f, colour)]
}

// Its front to the viewer: anticlockwise.
fn facing() -> list<Index>
    ensures len(result) == 6, all i in result :: i.n < 4
    uses { clock.deadline }
{ [Index { n: 0 }, Index { n: 3 }, Index { n: 2 },
   Index { n: 0 }, Index { n: 2 }, Index { n: 1 }] }

fn away() -> list<Index>
    ensures len(result) == 6, all i in result :: i.n < 4
    uses { clock.deadline }
{ [Index { n: 0 }, Index { n: 2 }, Index { n: 3 },
   Index { n: 0 }, Index { n: 1 }, Index { n: 2 }] }

fn plain() -> Look uses { }
{
    Look { source: One, under: Zero, depth: Always, sides: Both, stencil: Ignore,
           paints: true, paints_alpha: true, hides: false, nudge: 0.0f,
           nudge_slope: 0.0f, left: 0, top: 0, across: 8192, down: 8192 }
}
"""

VS = """#version 450
layout(location = 0) in vec4 p;
layout(location = 1) in vec2 st;
layout(location = 2) in vec3 n;
layout(location = 3) in vec3 a;
layout(location = 4) in vec3 b;
layout(location = 5) in vec4 col;
out vec2 uv; out vec4 c; out vec3 dn, da, db;
void main() { gl_Position = p; uv = st; c = col; dn = n; da = a; db = b; }
"""


def fragment(main, decls=""):
    return ("#version 450\nin vec2 uv; in vec4 c; in vec3 dn, da, db;\n"
            f"uniform vec4 v[64];\n{decls}\nout vec4 o;\n"
            f"void main() {{ {main} }}\n")


TWO_D = "layout(binding = 0) uniform sampler2D t0;"
FS = {"colour": fragment("o = c;"),
      "texture": fragment("o = texture(t0, uv);", TWO_D),
      "lod": fragment("o = textureLod(t0, uv, v[0].x);", TWO_D),
      "cube": fragment("o = textureLod(t0, v[0].xyz, v[0].w);",
                       "layout(binding = 0) uniform samplerCube t0;"),
      "two": fragment("o = texture(t0, uv) + texture(t7, uv);",
                      TWO_D + "layout(binding = 7) uniform sampler2D t7;"),
      "far": fragment("o = vec4(texture(t0, uv).rgb, 1.0);", TWO_D),
      "value": fragment("o = v[int(gl_FragCoord.x)];"),
      "parts": fragment("o = vec4(gl_FragCoord.x < 1.0 ? dn : "
                        "gl_FragCoord.x < 2.0 ? da : db, 1.0);")}


class Scene:
    """A program, and the bytes it reads: shaders first, then what `give`
       puts after them. `body` is what runs once they are in."""

    def __init__(self, width, height, *shaders):
        self.width, self.height, self.data, self.lines = width, height, b"", []
        for k in shaders:
            a = self.give(VS.encode())
            b = self.give(FS[k].encode())
            self.lines.append(f"program(c, xs, {a}, {b}, {len(self.data)});")
        self.frames = 0

    def give(self, blob):
        at = len(self.data)
        self.data += blob
        return at

    def do(self, text):
        self.lines.append(text)

    def out(self):
        self.lines.append("out(c);")
        self.frames += 1

    def source(self):
        body = "\n        ".join(self.lines)
        return PRELUDE + f"""
fn main() -> u8
    uses {{ canvas.canvas, io.read, io.write, clock.deadline }}
{{
    let xs = read_all().bytes;
    if len(xs) == {len(self.data)} {{
        let c = open({self.width}, {self.height}, false);
        let none: list<Value> = [];
        let bare: list<Index> = [];
        {body}
        close(c);
        0
    }} else {{ 2 }}
}}
"""

    def run(self, folder, name, flags=SANITISE):
        """[frame], each a list of rows of (r, g, b, a)."""
        path = os.path.join(folder, name + ".hew")
        exe = os.path.join(folder, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(self.source())
        hewc.build(path, "main", exe, flags)
        # The window system leaves a few kilobytes of a context behind. A
        # leak of the canvas's own, or of the program's, is still a failure.
        supp = os.path.join(folder, "lsan")
        with open(supp, "w") as f:
            f.write("leak:libSDL2\n")
        env = quiet()
        env["LSAN_OPTIONS"] = f"suppressions={supp}:print_suppressions=0"
        r = subprocess.run([exe], input=self.data, capture_output=True,
                           env=env, timeout=300)
        size = self.width * self.height * 4
        if r.returncode or len(r.stdout) != size * self.frames:
            raise RuntimeError(f"ended {r.returncode}, {len(r.stdout)} bytes: "
                               + r.stderr.decode(errors="replace")[-2000:])
        return [[[tuple(r.stdout[f * size + 4 * (y * self.width + x):][:4])
                  for x in range(self.width)] for y in range(self.height)]
                for f in range(self.frames)]


def rgba(r, g, b, a=255):
    return r | g << 8 | b << 16 | a << 24


BLACK, RED, GREEN, BLUE = (0, 0, 0, 0), (255, 0, 0, 255), (0, 255, 0, 255), \
    (0, 0, 255, 255)


def near(got, want, by=1):
    return all(abs(g - w) <= by for g, w in zip(got, want))


def differs(frame, want, by=1):
    """The first few pixels that are not what `want(x, y)` says, where it says."""
    bad = []
    for y, row in enumerate(frame):
        for x, p in enumerate(row):
            w = want(x, y)
            if w is not None and not near(p, w, by):
                bad.append(f"({x},{y}) is {p}, not {w}")
    return "; ".join(bad[:4])


# ── the scenes ──────────────────────────────────────────────────────────

def triangle():
    s = Scene(16, 16, "colour")
    red = rgba(255, 0, 0)
    s.do(f"""let t = mesh(c, [corner(-1.0f, -1.0f, 0.0f, 0.0f, 0.0f, {red}),
                         corner(1.0f, -1.0f, 0.0f, 0.0f, 0.0f, {red}),
                         corner(-1.0f, 1.0f, 0.0f, 0.0f, 0.0f, {red})],
                     [Index {{ n: 0 }}, Index {{ n: 1 }}, Index {{ n: 2 }}]);""")
    s.out()                                             # as `open` leaves it
    s.do("draw(c, t, 0, 3, 0, plain(), none, bare);")
    s.out()
    # The bytes of `colour`, low first, are red, green, blue, alpha.
    s.do(f"""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(17, 34, 51, 68)}),
                     facing());
        draw(c, q, 0, 6, 0, plain(), none, bare);""")
    s.out()
    s.do("clear(c, true, false, false);")
    s.out()

    def judge(f):
        # Below the diagonal from the top left: x < y, the edge left alone.
        yield "a picture starts black and clear", differs(f[0], lambda x, y: BLACK)
        yield "a triangle", differs(
            f[1], lambda x, y: RED if x < y else BLACK if x > y else None)
        yield "a colour's bytes", differs(f[2], lambda x, y: (17, 34, 51, 68))
        yield "clear", differs(f[3], lambda x, y: BLACK)
    return s, judge


FACTORS = ["Zero", "One", "Source", "LessSource", "Under", "LessUnder",
           "SourceAlpha", "LessSourceAlpha", "UnderAlpha", "LessUnderAlpha"]
UNDER, OVER = (100, 150, 200, 90), (200, 100, 50, 128)


def factor(name, i):
    return [0, 255, OVER[i], 255 - OVER[i], UNDER[i], 255 - UNDER[i], OVER[3],
            255 - OVER[3], UNDER[3], 255 - UNDER[3]][FACTORS.index(name)]


def blending():
    s = Scene(24, 2, "colour")
    s.do(f"""let a = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*UNDER)}),
                     facing());
        let b = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*OVER)}), facing());
        draw(c, a, 0, 6, 0, plain(), none, bare);
        let k = plain();
        k.across = 1;""")
    pairs = [(f, "Zero") for f in FACTORS] + [("Zero", f) for f in FACTORS] \
        + [("One", "One")]
    for i, (a, b) in enumerate(pairs):
        s.do(f"k.left = {i}; k.source = {a}; k.under = {b}; "
             f"draw(c, b, 0, 6, 0, k, none, bare);")
    s.do("""k.left = 21; k.source = One; k.under = Zero; k.paints = false;
        draw(c, b, 0, 6, 0, k, none, bare);
        k.left = 22; k.paints = true; k.paints_alpha = false;
        draw(c, b, 0, 6, 0, k, none, bare);""")
    s.out()
    want = [tuple(min(255, round((OVER[i] * factor(a, i)
                                  + UNDER[i] * factor(b, i)) / 255))
                  for i in range(4)) for a, b in pairs]
    want += [UNDER[:3] + OVER[3:], OVER[:3] + UNDER[3:], UNDER]

    def judge(f):
        for i, (a, b) in enumerate(pairs):
            yield f"blend {a}, {b}", differs(
                f[0], lambda x, y: want[i] if x == i else None)
        yield "paints and paints_alpha each hold their own", differs(
            f[0], lambda x, y: want[x] if x >= 21 else None)
    return s, judge


def depths():
    s = Scene(12, 2, "colour")

    def at(name, z, colour):
        s.do(f"let {name} = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, {z}f, "
             f"{rgba(*colour)}), facing());")

    at("mid", 0.5, GREEN)
    at("level", 0.5, RED)                       # `mid` in another colour
    at("close_by", 0.25, RED)
    at("far", 0.75, BLUE)
    s.do("""let k = plain(); k.hides = true;
        draw(c, mid, 0, 6, 0, k, none, bare);
        k.across = 1;""")

    def col(x, *draws):
        s.do(f"k.left = {x};")
        for mesh, depth, hides in draws:
            s.do(f"k.depth = {depth}; k.hides = {hides}; "
                 f"draw(c, {mesh}, 0, 6, 0, k, none, bare);")

    col(0, ("close_by", "Nearer", "true"))                      # passes
    col(1, ("far", "Nearer", "true"))                           # fails
    col(2, ("level", "Nearer", "true"))                         # not nearer
    col(3, ("level", "Same", "false"))                          # the same
    col(4, ("close_by", "Same", "false"))                       # not the same
    # `Always` wrote the far depth and the next wrote none, so `mid` passes.
    col(5, ("far", "Always", "true"), ("close_by", "Nearer", "false"),
        ("mid", "Nearer", "false"))
    col(6, ("close_by", "Nearer", "false"), ("level", "Same", "false"))
    s.do("k.nudge = -4.0f;")
    col(7, ("level", "Nearer", "false"))                        # pulled nearer
    s.do("k.nudge = 4.0f;")
    col(8, ("level", "Same", "false"))                          # pushed away
    s.do("k.nudge = 0.0f; k.nudge_slope = -4.0f;")
    col(9, ("level", "Nearer", "false"))                        # flat: no slope
    s.do("k.nudge_slope = 0.0f; clear(c, false, true, false);")
    col(10, ("far", "Nearer", "true"))                          # nothing in front
    s.out()
    want = [RED, GREEN, GREEN, RED, GREEN, GREEN, RED, RED, GREEN, GREEN, BLUE, GREEN]
    return s, lambda f: [("depth: nearer, same, always, hides and nudge",
                          differs(f[0], lambda x, y: want[x]))]


def slopes():
    """A nudge by the slope moves a tilted face, which a flat one has none of."""
    s = Scene(8, 8, "colour")
    for name, colour in (("g", GREEN), ("r", RED)):
        s.do(f"""let {name} = mesh(c, [corner(-1.0f, 1.0f, 0.2f, 0.0f, 0.0f, {rgba(*colour)}),
                              corner(1.0f, 1.0f, 0.8f, 0.0f, 0.0f, {rgba(*colour)}),
                              corner(1.0f, -1.0f, 0.8f, 0.0f, 0.0f, {rgba(*colour)}),
                              corner(-1.0f, -1.0f, 0.2f, 0.0f, 0.0f, {rgba(*colour)})],
                          facing());""")
    s.do("""let k = plain(); k.hides = true;
        draw(c, g, 0, 6, 0, k, none, bare);
        k.hides = false; k.depth = Nearer;
        draw(c, r, 0, 6, 0, k, none, bare);""")
    s.out()
    s.do("k.nudge_slope = -1.0f; draw(c, r, 0, 6, 0, k, none, bare);")
    s.out()
    return s, lambda f: [
        ("depth: a face is not nearer than itself",
         differs(f[0], lambda x, y: GREEN)),
        ("depth: nudged by its slope it is",
         differs(f[1], lambda x, y: RED))]


def same_depth():
    """What `open` leaves is a depth of 1, and `Same` sees it."""
    s = Scene(2, 1, "colour")
    s.do(f"""let r = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 1.0f, {rgba(*RED)}), facing());
        let b = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.5f, {rgba(*BLUE)}), facing());
        let k = plain(); k.depth = Same; k.across = 1;
        draw(c, r, 0, 6, 0, k, none, bare);
        k.left = 1;
        draw(c, b, 0, 6, 0, k, none, bare);""")
    s.out()
    return s, lambda f: [("depth: clear leaves 1, the farthest",
                          differs(f[0], lambda x, y: [RED, BLACK][x]))]


def culling():
    s = Scene(6, 1, "colour")
    s.do(f"""let f = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*RED)}), facing());
        let b = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*BLUE)}), away());
        let k = plain(); k.across = 1;""")
    for i, (side, m) in enumerate([(s_, m) for s_ in ("Front", "Back", "Both")
                                   for m in ("f", "b")]):
        s.do(f"k.left = {i}; k.sides = {side}; draw(c, {m}, 0, 6, 0, k, none, bare);")
    s.out()
    want = [RED, BLACK, BLACK, BLUE, RED, BLUE]
    return s, lambda f: [("culling: each side of each face",
                          differs(f[0], lambda x, y: want[x]))]


def scissor():
    s = Scene(8, 8, "colour")
    s.do(f"""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*RED)}), facing());
        let k = plain();
        let low: i32 = -2147483647;""")
    boxes = [(2, 1, 3, 4), (-5, -2, 7, 3), (0, 0, 0, 8), (8, 0, 8, 8),
             (2147483647, 2147483647, 4294967295, 4294967295),
             (-2147483648, -2147483648, 4294967295, 4294967295),
             (-2147483648, 0, 2147483647, 8), (6, 5, 4294967295, 4294967295)]
    for l, t, w, h in boxes:
        low = "low - 1"
        s.do(f"clear(c, true, false, false); k.left = {l if l > -2147483648 else low}; "
             f"k.top = {t if t > -2147483648 else low}; k.across = {w}; "
             f"k.down = {h}; draw(c, q, 0, 6, 0, k, none, bare);")
        s.out()

    def judge(f):
        for frame, (l, t, w, h) in zip(f, boxes):
            yield f"scissor {(l, t, w, h)}", differs(
                frame, lambda x, y: RED if l <= x < l + w and t <= y < t + h
                else BLACK)
    return s, judge


def shadows():
    """A floor at depth 0.6, and volumes that are boxes seen face on: a near
       face showing its front, a far one its back, and sides seen edge on."""
    s = Scene(16, 4, "colour")
    dim, lit = (40, 40, 40, 255), (200, 200, 200, 255)

    def face(name, x0, x1, z, ix):
        s.do(f"let {name} = mesh(c, square({x0}f, -1.0f, {x1}f, 1.0f, {z}f, "
             f"{rgba(9, 9, 9)}), {ix}());")

    s.do(f"""let floor = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.6f, {rgba(*dim)}), facing());
        let lamp = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.6f, {rgba(*lit)}), facing());""")
    # Quarters of the picture: the volume around the floor, in front of it,
    # behind it, and none.
    for n, x0, z0, z1 in (("a", -1.0, 0.4, 0.8), ("b", -0.5, 0.1, 0.2),
                          ("d", 0.0, 0.8, 0.9)):
        face(n + "n", x0, x0 + 0.5, z0, "facing")
        face(n + "f", x0, x0 + 0.5, z1, "away")
    s.do("""let base = plain(); base.hides = true; base.depth = Nearer;
        let tally = plain(); tally.depth = Nearer; tally.hides = true;
        let shine = plain(); shine.depth = Same; shine.stencil = Lit;""")
    for way in ("CountPassed", "CountFailed"):
        for order in (("n", "f"), ("f", "n")):
            s.do(f"clear(c, true, true, true); "
                 f"draw(c, floor, 0, 6, 0, base, none, bare); tally.stencil = {way};")
            for v in "abd":
                for side in order:
                    s.do(f"draw(c, {v}{side}, 0, 6, 0, tally, none, bare);")
            s.out()                     # counting painted nothing
            s.do("draw(c, lamp, 0, 6, 0, shine, none, bare);")
            s.out()
    # The count is of 8 bits and wraps: 255 passes leave it dark, 256 lit.
    s.do("""clear(c, true, true, true);
        draw(c, floor, 0, 6, 0, base, none, bare);
        tally.stencil = CountPassed;
        tally.across = 8;
        let i: u32 = 0;
        while i < 255
            invariant i <= 255, c.width == 16, c.height == 4,
                      len(c.kept.meshes) == 8,
                      all j in 0 .. 8 :: c.kept.meshes[j].indices == 6,
                      c.kept.programs == 1, tally.across == 8
            decreases 255 - i
        { draw(c, an, 0, 6, 0, tally, none, bare); i = i + 1 };
        tally.left = 8;
        draw(c, an, 0, 6, 0, tally, none, bare);""")
    s.do("""tally.left = 0; tally.across = 16;""")
    s.do("draw(c, lamp, 0, 6, 0, shine, none, bare);")
    s.out()
    # `an` covers the first quarter only: in its box 0..8 it has 255 counts.
    s.do("""draw(c, an, 0, 6, 0, tally, none, bare);
        draw(c, lamp, 0, 6, 0, shine, none, bare);""")
    s.out()

    def judge(f):
        for i, way in enumerate(("passed", "passed, far face first", "failed",
                                 "failed, far face first")):
            yield f"stencil {way}: counting paints nothing", differs(
                f[2 * i], lambda x, y: dim)
            yield f"stencil {way}: the volume around the floor darkens it", differs(
                f[2 * i + 1], lambda x, y: dim if x < 4 else lit)
        yield "stencil: 255 counts are not lit", differs(
            f[8], lambda x, y: dim if x < 4 else lit)
        yield "stencil: 256 counts wrap to lit", differs(
            f[9], lambda x, y: lit)
    return s, judge


def put(s, name, t, face, level, across, side, blob):
    """Sends `blob`, from somewhere that is not the start of the file."""
    s.give(b"\xee" * 3)
    at = s.give(blob)
    s.do(f"send(c, {name}, {face}, {level}, Side({across}), Side({side}), xs, {at});")


def make(s, name, w, h, levels, form, cube=False, repeats=False, smooth=False):
    s.do(f"let {name} = texture(c, Texture {{ width: {w}, height: {h}, levels: "
         f"{levels}, form: {form}, cube: {str(cube).lower()} }}, "
         f"{str(repeats).lower()}, {str(smooth).lower()});")


# A block of red, blue and the two between, a column each.
COLOURS = struct.pack("<HH4B", 0xF800, 0x001F, *[0b11100100] * 4)
COLUMNS = [(255, 0, 0), (0, 0, 255), (170, 0, 85), (85, 0, 170)]


def forms():
    s = Scene(4, 4, "texture")
    s.do(f"""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());""")
    texels = bytes(v for y in range(4) for x in range(4)
                   for v in (x * 60, y * 60, 7, 100 + x + 4 * y))
    # DXT3: four bits of alpha a texel. DXT5: two ends, three bits a texel.
    dxt3 = struct.pack("<Q", sum(i << 4 * i for i in range(16))) + COLOURS
    dxt5 = bytes([250, 5]) + sum((i % 2) << 3 * i for i in range(16)
                                 ).to_bytes(6, "little") + COLOURS
    shown = []
    for name, form, blob in (("r", "Rgba", texels), ("dxt1", "Dxt1", COLOURS),
                             ("dxt3", "Dxt3", dxt3), ("dxt5", "Dxt5", dxt5)):
        make(s, name, 4, 4, 1, form)
        s.do(f"draw(c, q, 0, 6, 0, plain(), none, [Index {{ n: {name} }}]);")
        s.out()                                 # before it is sent: bytes of 0
        put(s, name, form, 0, 0, 4, 4, blob)
        s.do(f"draw(c, q, 0, 6, 0, plain(), none, [Index {{ n: {name} }}]);")
        s.out()
        shown.append(name)

    def judge(f):
        for i, (form, blank) in enumerate((("Rgba", 0), ("Dxt1", 255),
                                           ("Dxt3", 0), ("Dxt5", 0))):
            yield f"{form}: nothing sent reads as bytes of 0", differs(
                f[2 * i], lambda x, y: (0, 0, 0, blank))
        yield "Rgba: a texel a pixel, the first row at the top", differs(
            f[1], lambda x, y: (x * 60, y * 60, 7, 100 + x + 4 * y), 0)
        yield "Dxt1", differs(f[3], lambda x, y: COLUMNS[x] + (255,), 2)
        yield "Dxt3", differs(f[5], lambda x, y: COLUMNS[x] + (17 * (4 * y + x),), 2)
        yield "Dxt5", differs(f[7], lambda x, y: COLUMNS[x] + ((250, 5)[x % 2],), 2)
    return s, judge


def flat(r, g, b, n):
    return bytes([r, g, b, 255]) * n


def solid(r5, g6, b5):
    return struct.pack("<HHI", r5 << 11 | g6 << 5 | b5, 0, 0)


def mips():
    s = Scene(2, 2, "lod")
    s.do("""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());""")
    want = []

    def look(name, level, colour):
        s.do(f"draw(c, q, 0, 6, 0, plain(), [Value {{ v: {level}.0f }}, "
             f"Value {{ v: 0.0f }}, Value {{ v: 0.0f }}, Value {{ v: 0.0f }}], "
             f"[Index {{ n: {name} }}]);")
        s.out()
        want.append((f"level {level} of {name}", colour))

    make(s, "plainly", 4, 4, 3, "Rgba")
    for level, colour in enumerate([(9, 0, 0), (0, 90, 0), (0, 0, 190)]):
        n = 4 >> level
        put(s, "plainly", "Rgba", 0, level, n, n, flat(*colour, n * n))
    for level, colour in enumerate([(9, 0, 0), (0, 90, 0), (0, 0, 190)]):
        look("plainly", level, colour + (255,))
    # A texture of 1 by 1 with 14 levels asked: there is one, and the rest
    # that is sent is dropped.
    make(s, "dot", 1, 1, 14, "Rgba")
    put(s, "dot", "Rgba", 0, 0, 1, 1, flat(1, 2, 3, 1))
    put(s, "dot", "Rgba", 0, 13, 1, 1, flat(200, 200, 200, 1))
    look("dot", 0, (1, 2, 3, 255))
    make(s, "dots", 1, 1, 14, "Dxt5")
    put(s, "dots", "Dxt5", 0, 13, 1, 1, bytes(16))
    put(s, "dots", "Dxt5", 0, 0, 1, 1, b"\xff\xff" + bytes(6) + solid(31, 0, 0))
    look("dots", 0, RED)
    # Blocks for levels smaller than 4 by 4, and sides that are no multiple
    # of 4: each still takes whole blocks.
    for name, w, h in (("odd", 5, 7), ("eight", 8, 8)):
        levels = max(w, h).bit_length()
        make(s, name, w, h, levels, "Dxt1")
        for level in range(levels):
            a, b = max(w >> level, 1), max(h >> level, 1)
            put(s, name, "Dxt1", 0, level, a, b,
                solid(level * 8, 0, 31) * (((a + 3) // 4) * ((b + 3) // 4)))
        for level in range(levels):
            r = level * 8
            look(name, level, (r << 3 | r >> 2, 0, 255, 255))
    return s, lambda f: [(n, differs(f[i], lambda x, y: c))
                         for i, (n, c) in enumerate(want)]


def many():
    """More textures and meshes than a list has room for by doubling each time
    it is given one: it is to grow when it is full, and not before."""
    s = Scene(4, 4, "texture")
    at = s.give(b"".join(flat(i, 200, 3, 1) for i in range(80)))
    s.do(f"""let n: u32 = 0;
        while n < 80
            invariant n <= 80, c.width == 4, c.height == 4, c.kept.programs == 1,
                      len(c.kept.textures) == n, len(c.kept.meshes) == n,
                      len(xs) == {at + 320}
            decreases 80 - n
        {{
            texture(c, Texture {{ width: 1, height: 1, levels: 1, form: Rgba,
                                 cube: false }}, false, false);
            mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());
            send(c, n, 0, 0, Side(1), Side(1), xs, {at} + n * 4);
            draw(c, n, 0, 6, 0, plain(), none, [Index {{ n: n }}]);
            out(c);
            n = n + 1
        }};""")
    s.frames = 80
    return s, lambda f: [(f"texture and mesh {i} of 80",
                          differs(f[i], lambda x, y: (i, 200, 3, 255)))
                         for i in range(80)]


FACES = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def cubes():
    s = Scene(2, 2, "cube")
    s.do("""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());""")
    make(s, "r", 2, 2, 2, "Rgba", cube=True)
    make(s, "d", 4, 4, 3, "Dxt1", cube=True)
    for face in range(6):
        put(s, "r", "Rgba", face, 0, 2, 2, flat(face * 40, 10, 0, 4))
        put(s, "r", "Rgba", face, 1, 1, 1, flat(face * 40, 20, 0, 1))
        for level, n in enumerate((4, 2, 1)):
            put(s, "d", "Dxt1", face, level, n, n, solid(face * 5, 63 * level // 2, 0))
    want = []
    for name, level in (("r", 0), ("r", 1), ("d", 0), ("d", 2)):
        for face, (x, y, z) in enumerate(FACES):
            s.do(f"draw(c, q, 0, 6, 0, plain(), [Value {{ v: {x}.0f }}, "
                 f"Value {{ v: {y}.0f }}, Value {{ v: {z}.0f }}, "
                 f"Value {{ v: {level}.0f }}], [Index {{ n: {name} }}]);")
            s.out()
            r = face * 5
            want.append((f"cube {name}, face {face}, level {level}",
                         (face * 40, 10 + 10 * level, 0, 255) if name == "r"
                         else (r << 3 | r >> 2, 255 if level else 0, 0, 255)))
    return s, lambda f: [(n, differs(f[i], lambda x, y: c))
                         for i, (n, c) in enumerate(want)]


def sampling():
    """Repeating and clamping; smooth and not; two textures at once."""
    s = Scene(4, 1, "texture", "two")
    s.do("""let wide = mesh(c, [corner(-1.0f, 1.0f, 0.0f, -0.5f, 0.5f, 0),
                           corner(1.0f, 1.0f, 0.0f, 1.5f, 0.5f, 0),
                           corner(1.0f, -1.0f, 0.0f, 1.5f, 0.5f, 0),
                           corner(-1.0f, -1.0f, 0.0f, -0.5f, 0.5f, 0)], facing());
        let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());""")
    two = flat(200, 0, 0, 1) + flat(0, 100, 0, 1)
    for name, repeats, smooth in (("edge", False, False), ("tiled", True, False),
                                  ("soft", False, True)):
        make(s, name, 2, 1, 1, "Rgba", repeats=repeats, smooth=smooth)
        put(s, name, "Rgba", 0, 0, 2, 1, two)
    for name in ("edge", "tiled"):
        s.do(f"draw(c, wide, 0, 6, 0, plain(), none, [Index {{ n: {name} }}]);")
        s.out()
    s.do("draw(c, q, 0, 6, 0, plain(), none, [Index { n: soft }]);")
    s.out()
    make(s, "blue", 1, 1, 1, "Rgba")
    put(s, "blue", "Rgba", 0, 0, 1, 1, flat(0, 0, 55, 1))
    s.do("""let z: Index = Index { n: blue };
        draw(c, q, 0, 6, 1, plain(), none,
             [Index { n: edge }, z, z, z, z, z, z, z]);""")
    s.out()
    # Fewer textures than the last draw: the unit is not left as it was.
    s.do("draw(c, q, 0, 6, 1, plain(), none, [Index { n: edge }]);")
    s.out()
    a, b = (200, 0, 0, 255), (0, 100, 0, 255)

    def judge(f):
        yield "an edge goes on", differs(f[0], lambda x, y: [a, a, b, b][x])
        yield "a texture repeats", differs(f[1], lambda x, y: [b, a, b, a][x])
        yield "smooth blends", differs(
            f[2], lambda x, y: [a, (150, 25, 0, 255), (50, 75, 0, 255), b][x], 2)
        yield "two textures at once", differs(
            f[3], lambda x, y: [(200, 0, 55, 255), (200, 0, 55, 255),
                                (0, 100, 55, 255), (0, 100, 55, 255)][x])
        yield "a unit not given is empty", differs(
            f[4], lambda x, y: [a, a, b, b][x])
    return s, judge


def aslant():
    """Eight texels a pixel one way and one the other: sharp only if smooth."""
    s = Scene(8, 8, "texture")
    s.do("""let q = mesh(c, [corner(-1.0f, 1.0f, 0.0f, 0.0f, 0.0f, 0),
                        corner(1.0f, 1.0f, 0.0f, 0.125f, 0.0f, 0),
                        corner(1.0f, -1.0f, 0.0f, 0.125f, 1.0f, 0),
                        corner(-1.0f, -1.0f, 0.0f, 0.0f, 1.0f, 0)], facing());""")
    for name, smooth in (("long_", True), ("near_", False)):
        make(s, name, 64, 64, 7, "Rgba", repeats=True, smooth=smooth)
        for level in range(7):
            n = 64 >> level
            put(s, name, "Rgba", 0, level, n, n,
                flat(*((0, 0, 255) if level else (255, 0, 0)), n * n))
        s.do(f"draw(c, q, 0, 6, 0, plain(), none, [Index {{ n: {name} }}]);")
        s.out()

    def judge(f):
        soft = [p for row in f[0] for p in row if p[0] < 128]
        yield "smooth is sharp aslant", str(soft[:4]) if soft else ""
        yield "nearest is not", differs(f[1], lambda x, y: BLUE)
    return s, judge


def grabbing():
    s = Scene(12, 10, "colour", "texture")
    s.do(f"""let r = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*RED)}), facing());
        let g = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(0, 255, 0, 77)}), facing());
        let k = plain(); k.across = 2; k.down = 3;
        draw(c, r, 0, 6, 0, k, none, bare);
        k.left = 5; k.top = 6;
        draw(c, g, 0, 6, 0, k, none, bare);""")
    make(s, "kept", 8, 8, 1, "Rgba")
    make(s, "whole", 12, 10, 1, "Rgba")
    s.do("""grab(c, kept);
        grab(c, whole);
        clear(c, true, true, true);
        let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());
        draw(c, q, 0, 6, 1, plain(), none, [Index { n: whole }]);""")
    s.out()
    s.do("draw(c, q, 0, 6, 1, plain(), none, [Index { n: kept }]);")
    s.out()

    def was(x, y):
        if x < 2 and y < 3:
            return RED
        return (0, 255, 0, 77) if 5 <= x < 7 and 6 <= y < 9 else BLACK

    def judge(f):
        yield "grab the whole picture", differs(f[0], was, 0)
        yield "grab its top left", differs(
            f[1], lambda x, y: was(int((x + .5) * 8 / 12), int((y + .5) * 8 / 10)), 0)
    return s, judge


def distances():
    """How far away is what was drawn, grabbed, and read by a shader."""
    s = Scene(8, 8, "colour", "far")
    s.do(f"""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*RED)}), facing());
        let slope = mesh(c, [corner(-1.0f, 1.0f, 0.0f, 0.0f, 0.0f, 0),
                             corner(1.0f, 1.0f, 1.0f, 0.0f, 0.0f, 0),
                             corner(1.0f, -1.0f, 1.0f, 0.0f, 0.0f, 0),
                             corner(-1.0f, -1.0f, 0.0f, 0.0f, 0.0f, 0)], facing());
        let flat_ = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.4f, 0), facing());
        let deep = plain(); deep.hides = true; deep.depth = Nearer;""")
    make(s, "d", 8, 8, 1, "Distance")
    make(s, "small", 4, 4, 1, "Distance")
    make(s, "round", 4, 4, 3, "Distance", cube=True)
    see = "draw(c, q, 0, 6, 1, plain(), none, [Index {{ n: {} }}]);".format
    s.do(see("d"))
    s.out()                                             # nothing grabbed yet
    s.do(f"""clear(c, true, true, true);
        grab(c, d);
        {see("d")}""")
    s.out()                                             # nothing in front
    s.do(f"""draw(c, slope, 0, 6, 0, deep, none, bare);
        grab(c, d);
        grab(c, small);
        draw(c, flat_, 0, 6, 0, deep, none, bare);
        {see("d")}""")
    s.out()                                             # as it was when grabbed
    s.do(see("small"))
    s.out()
    # Read while what hides is what it was grabbed from, as smoke does.
    s.do(f"""grab(c, d);
        clear(c, true, false, false);
        let near_ = plain(); near_.depth = Nearer;
        draw(c, q, 0, 6, 1, near_, none, [Index {{ n: d }}]);""")
    s.out()

    def grey(z):
        return (round(z * 255), 0, 0, 255)

    def judge(f):
        yield "Distance: 0 until it is grabbed", differs(f[0], lambda x, y: grey(0))
        yield "a clear canvas is as far as there is", differs(
            f[1], lambda x, y: grey(1))
        yield "grab how far away it is", differs(
            f[2], lambda x, y: grey((x + .5) / 8))
        yield "grab the top left of that", differs(
            f[3], lambda x, y: grey((x // 2 + .5) / 8))
        yield "a Distance is read where the canvas still hides", differs(
            f[4], lambda x, y: grey(min((x + .5) / 8, .4)))
    return s, judge


def moving():
    s = Scene(8, 2, "colour")
    red, green, blue = rgba(*RED), rgba(*GREEN), rgba(*BLUE)
    s.do(f"""let m = mesh(c, square(-1.0f, -1.0f, -0.5f, 1.0f, 0.0f, {red}), facing());
        let other = mesh(c, square(0.5f, -1.0f, 1.0f, 1.0f, 0.0f, {blue}), facing());
        draw(c, m, 0, 6, 0, plain(), none, bare);""")
    s.out()
    # The same mesh, still bound, has its corners replaced.
    s.do(f"""move(c, m, square(-0.5f, -1.0f, 0.0f, 1.0f, 0.0f, {red}));
        clear(c, true, false, false);
        draw(c, m, 0, 6, 0, plain(), none, bare);""")
    s.out()
    # Larger: two squares where there was one.
    s.do(f"""remake(c, m, [corner(-1.0f, 1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(-1.0f, -1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(-0.5f, -1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(-0.5f, 1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(0.0f, 1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(0.0f, -1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(0.5f, -1.0f, 0.0f, 0.0f, 0.0f, {green}),
                      corner(0.5f, 1.0f, 0.0f, 0.0f, 0.0f, {green})],
               [Index {{ n: 0 }}, Index {{ n: 1 }}, Index {{ n: 2 }},
                Index {{ n: 0 }}, Index {{ n: 2 }}, Index {{ n: 3 }},
                Index {{ n: 4 }}, Index {{ n: 5 }}, Index {{ n: 6 }},
                Index {{ n: 4 }}, Index {{ n: 6 }}, Index {{ n: 7 }}]);
        clear(c, true, false, false);
        draw(c, m, 0, 12, 0, plain(), none, bare);
        draw(c, other, 0, 6, 0, plain(), none, bare);""")
    s.out()
    s.do("""clear(c, true, false, false);
        draw(c, m, 6, 12, 0, plain(), none, bare);
        draw(c, m, 3, 3, 0, plain(), none, bare);
        draw(c, m, 12, 12, 0, plain(), none, bare);""")
    s.out()
    # Nothing: a mesh of no corners, one of corners and no indices, and a
    # mesh remade into each. Drawing none of them draws nothing.
    s.do("""let nothing: list<Corner> = [];
        let e = mesh(c, nothing, bare);
        let f = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), bare);
        move(c, e, nothing);
        clear(c, true, false, false);
        draw(c, e, 0, 0, 0, plain(), none, bare);
        draw(c, f, 0, 0, 0, plain(), none, bare);
        remake(c, m, nothing, bare);
        move(c, m, nothing);
        draw(c, m, 0, 0, 0, plain(), none, bare);""")
    s.out()
    s.do(f"""remake(c, e, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {red}), facing());
        draw(c, e, 0, 6, 0, plain(), none, bare);""")
    s.out()
    g, k = GREEN, BLACK

    def judge(f):
        for name, i, row in (
                ("a mesh", 0, [RED, RED, k, k, k, k, k, k]),
                ("move", 1, [k, k, RED, RED, k, k, k, k]),
                ("remake to a larger one", 2, [g, g, k, k, g, g, BLUE, BLUE]),
                ("part of a mesh, and none of one", 3, [k, k, k, k, g, g, k, k]),
                ("meshes of nothing", 4, [k] * 8),
                ("remake from nothing", 5, [RED] * 8)):
            yield name, differs(f[i], lambda x, y: row[x])
    return s, judge


def values():
    s = Scene(64, 1, "value", "parts")
    s.do("""let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());""")
    vs = ", ".join(f"Value {{ v: {i}.0f / 255.0f }}" for i in range(256))
    s.do(f"""let ramp: list<Value> = [{vs}];
        let few: list<Value> = [Value {{ v: 1.0f }}, Value {{ v: 0.0f }},
                                Value {{ v: 1.0f }}, Value {{ v: 1.0f }}];
        draw(c, q, 0, 6, 0, plain(), ramp, bare);""")
    s.out()
    s.do("draw(c, q, 0, 6, 0, plain(), few, bare);")
    s.out()
    s.do("draw(c, q, 0, 6, 0, plain(), none, bare);")
    s.out()
    # Every attribute of a corner arrives: n, a and b are the three axes.
    s.do("draw(c, q, 0, 6, 1, plain(), none, bare);")
    s.out()

    def given(x, y):
        return (4 * x, 4 * x + 1, 4 * x + 2, 4 * x + 3)

    def judge(f):
        yield "64 vectors", differs(f[0], given)
        yield "a few, and the rest as they were", differs(
            f[1], lambda x, y: (255, 0, 255, 255) if x == 0 else given(x, y))
        yield "none: what there was", differs(
            f[2], lambda x, y: (255, 0, 255, 255) if x == 0 else given(x, y))
        yield "n, a and b", differs(
            f[3], lambda x, y: [(0, 0, 255, 255), RED, GREEN, GREEN][min(x, 3)])
    return s, judge


def hostile():
    """Everything the contracts let in that GL might not like."""
    s = Scene(4, 4, "colour", "lod")
    s.do(f"""let zero = 0.0f;
        let inf = 1.0f / zero;
        let nan = zero / zero;
        let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, {rgba(*RED)}), facing());
        let bad = mesh(c, [corner(nan, inf, nan, inf, nan, 0), corner(inf, -inf, inf, nan, inf, 0),
                           corner(-inf, nan, -inf, inf, inf, 0), corner(nan, nan, nan, nan, nan, 0)],
                       facing());
        let k = plain(); k.nudge = nan; k.nudge_slope = inf; k.depth = Nearer;
        k.hides = true;
        draw(c, bad, 0, 6, 0, k, [Value {{ v: nan }}, Value {{ v: inf }},
             Value {{ v: -inf }}, Value {{ v: nan }}], bare);
        draw(c, q, 0, 6, 1, k, [Value {{ v: nan }}, Value {{ v: inf }},
             Value {{ v: -inf }}, Value {{ v: nan }}], bare);
        show(c);
        show(c);
        capture(c, true);
        capture(c, false);
        let at = now(c);
        let e = event(c);
        let i: u32 = 0;
        while i < 1000 && e.kind != 0
            invariant i <= 1000, c.width == 4, c.height == 4, len(c.kept.meshes) == 2,
                      c.kept.meshes[0].indices == 6, c.kept.programs == 2,
                      len(c.kept.textures) == 0
            decreases 1000 - i
        {{ e = event(c); i = i + 1 }};
        let got: list<Byte> = [];
        pixels(c, 0, 4, got);
        pixels(c, 4, 0, got);
        clear(c, true, true, true);
        draw(c, q, 0, 6, 0, plain(), none, bare);""")
    s.out()
    return s, lambda f: [("NaN, infinity and nothing are survived",
                          differs(f[0], lambda x, y: RED))]


def largest():
    """The largest canvas and texture that are allowed, and the smallest. And a
       second canvas once the first is closed."""
    s = Scene(8192, 8192, "colour")
    make(s, "big", 8192, 8192, 14, "Dxt1")
    make(s, "bigger", 8192, 8192, 14, "Rgba")
    make(s, "round", 1024, 1024, 11, "Dxt5", cube=True)
    make(s, "deep", 8192, 8192, 1, "Distance")
    s.do("""grab(c, bigger);
        grab(c, deep);
        show(c);
        close(c);
        let c = open(1, 1, false);
        program(c, xs, 0, 1, 2);""")
    # What is left to run is a canvas of 1 by 1, with no shader to compile.
    s.lines[-1] = "clear(c, true, true, true);"
    s.lines.append("let got: list<Byte> = [];")
    s.lines.append("pixels(c, 1, 1, got);")
    s.frames = 0
    return s, lambda f: [("8192 by 8192, and again at 1 by 1", "")]


SCENES = [triangle, blending, depths, slopes, same_depth, culling, scissor, shadows,
          forms, mips, cubes, many, sampling, aslant, grabbing, distances, moving, values,
          hostile, largest]


# ── what must be refused ────────────────────────────────────────────────

# For each trusted function: the parameters of one that calls it, the clauses
# that let it, and the call. Each clause is left out in turn, and `true` stands
# where none is left.
T = "len(c.kept.textures)"
TEX = "c.kept.textures[t]"
CALLS = {
    "open": ("w: u32, h: u32", ["w >= 1", "w <= 8192", "h >= 1", "h <= 8192"],
             "let c = open(w, h, false); close(c)"),
    "program": ("c: &mut Canvas, xs: list<Byte>, a: u32, b: u32, e: u32",
                ["c.kept.programs < 64", "a < b", "b < e", "e <= len(xs)"],
                "program(c, xs, a, b, e); true"),
    "texture": ("c: &mut Canvas, t: Texture",
                [f"{T} < 65536", "t.width >= 1", "t.width <= 8192",
                 "t.height >= 1", "t.height <= 8192", "t.levels >= 1",
                 "t.levels <= 14", "t.cube ==> t.width == t.height"],
                "texture(c, t, true, true); true"),
    "send": ("c: &mut Canvas, t: u32, face: u32, level: u32, across: Side, "
             "side: Side, xs: list<Byte>, at: u32",
             [f"t < {T}", f"{TEX}.form != Distance", f"level < {TEX}.levels",
              f"face < (if {TEX}.cube {{ 6 }} else {{ 1 }})",
              f"across == max(shr({TEX}.width, level), 1)",
              f"side == max(shr({TEX}.height, level), 1)", "at <= len(xs)",
              f"level_bytes({TEX}, side, across) <= len(xs) - at"],
             "send(c, t, face, level, across, side, xs, at)"),
    "grab": ("c: &mut Canvas, t: u32",
             [f"t < {T}", f"{TEX}.form == Rgba || {TEX}.form == Distance",
              f"!{TEX}.cube",
              f"{TEX}.width <= c.width", f"{TEX}.height <= c.height"],
             "grab(c, t)"),
    "mesh": ("c: &mut Canvas, xs: list<Corner>, is: list<Index>",
             ["len(c.kept.meshes) < 1048576", "all i in is :: i.n < len(xs)"],
             "mesh(c, xs, is); true"),
    "move": ("c: &mut Canvas, m: u32, xs: list<Corner>",
             ["m < len(c.kept.meshes)", "len(xs) == c.kept.meshes[m].corners"],
             "move(c, m, xs)"),
    "remake": ("c: &mut Canvas, m: u32, xs: list<Corner>, is: list<Index>",
               ["m < len(c.kept.meshes)", "all i in is :: i.n < len(xs)"],
               "remake(c, m, xs, is)"),
    "draw": ("c: &mut Canvas, m: u32, a: u32, b: u32, p: u32, look: Look, "
             "vs: list<Value>, ts: list<Index>",
             ["m < len(c.kept.meshes)", "a <= b",
              "b <= c.kept.meshes[m].indices", "(b - a) % 3 == 0",
              "p < c.kept.programs", "len(vs) <= 256", "len(vs) % 4 == 0",
              "len(ts) <= 8", f"all t in ts :: t.n < {T}"],
             "draw(c, m, a, b, p, look, vs, ts)"),
    "pixels": ("c: &mut Canvas, w: u32, h: u32, into: &mut list<Byte>",
               ["w <= c.width", "h <= c.height",
                "len(into) <= 4294967295 - w * h * 4"],
               "pixels(c, w, h, into)"),
}


def refusals(case):
    for name, (params, clauses, call) in CALLS.items():
        src = NAMES
        for k in range(-1, len(clauses)):
            kept = [c for i, c in enumerate(clauses) if i != k]
            # A clause that reads what the dropped one bounded goes too.
            src += (f"fn w{k + 1}({params}) -> bool\n    requires "
                    f"{', '.join(kept) or 'true'}\n    uses {{ canvas.canvas, "
                    f"clock.deadline }}\n{{ {call} }}\n")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "it.hew")
            with open(path, "w", encoding="utf-8") as f:
                f.write(src)
            checker = hewc.program(path)[1]
            if checker.errors:
                case(f"canvas: `{name}`: callers are well formed", False,
                     checker.errors[0])
                continue
            results = {}
            for o in hewvc.verify(checker):
                results.setdefault(o.owner, set()).add(o.result.kind)
        case(f"canvas: `{name}` is called with all it requires",
             results.get("w0") == {"PROVED"}, str(results.get("w0")))
        for k, clause in enumerate(clauses):
            got = results.get(f"w{k + 1}", set())
            case(f"canvas: `{name}` is refused without `{clause}`",
                 bool(got - {"PROVED"}), str(got))
    # And there is no `requires` in the module that is not in the table.
    with open(os.path.join(ROOT, "std", "canvas.hew"), encoding="utf-8") as f:
        text = f.read()
    owed = set(re.findall(r"^fn (\w+)[^\n]*(?:\n\s[^\n]*)*?\n\s+requires", text, re.M))
    case("canvas: every function that requires is refused something",
         owed == set(CALLS), f"{sorted(owed ^ set(CALLS))}")


def card(case, folder):
    """What the card refuses ends the process, and says why."""
    for name, shader, lines, says in (
            ("a shader that does not compile", "void main() { nonsense }", [],
             "GL refused"),
            # Its `v` is no `vec4`, which GL says when it is given one: the
            # debug callback is heard.
            ("a call GL will not take",
             "#version 450\nuniform float v[4]; out vec4 o;\n"
             "void main() { o = vec4(v[0]); }\n",
             ["let q = mesh(c, square(-1.0f, -1.0f, 1.0f, 1.0f, 0.0f, 0), facing());",
              "draw(c, q, 0, 6, 0, plain(), [Value { v: 1.0f }, Value { v: 1.0f }, "
              "Value { v: 1.0f }, Value { v: 1.0f }], bare);"], "GL refused"),
            ("a second canvas", None, ["let d = open(1, 1, false); close(d);"],
             "a second canvas")):
        s = Scene(4, 4)
        if shader:
            a = s.give(VS.encode())
            b = s.give(shader.encode())
            s.do(f"program(c, xs, {a}, {b}, {len(s.data)});")
        for line in lines:
            s.do(line)
        try:
            s.run(folder, "refused")
            got = "it was not refused"
        except RuntimeError as e:
            got = str(e)
        case(f"canvas: {name} ends the process",
             says in got and "Sanitizer" not in got, got[-600:])


def check(case):
    """All of it, for the suite."""
    refusals(case)
    with tempfile.TemporaryDirectory() as d:
        card(case, d)
        for make_ in SCENES:
            try:
                s, judge = make_()
                for name, wrong in judge(s.run(d, make_.__name__)):
                    case(f"canvas: {name}", not wrong, wrong)
            except Exception as e:                      # one is not all
                case(f"canvas: {make_.__name__}", False, str(e)[-3000:])


# ── what a frame costs ──────────────────────────────────────────────────

# Put before SDL's swap, so that the C being measured is the C that ships. It
# times, from one swap to the next, this process's processor time, the time by
# the clock until the swap is asked for, and by the card's own timer what was
# drawn.
SHIM = r"""
#define _GNU_SOURCE
#define GL_GLEXT_PROTOTYPES
#include <dlfcn.h>
#include <stdio.h>
#include <time.h>
#include <SDL2/SDL.h>
#include <SDL2/SDL_opengl.h>
#define RING 4
static GLuint query[RING];
static double cpu0, wall0, cpu[10000], wall[10000], gpu[10000];
static int n;
static double ms(clockid_t c) { struct timespec t; clock_gettime(c, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static void take(int f) { GLuint64 ns;
    glGetQueryObjectui64v(query[f % RING], GL_QUERY_RESULT, &ns); gpu[f] = ns / 1e6; }
void SDL_GL_SwapWindow(SDL_Window *w) {
    static void (*real)(SDL_Window *);
    if (!real) {
        real = (void (*)(SDL_Window *))dlsym(RTLD_NEXT, "SDL_GL_SwapWindow");
        glCreateQueries(GL_TIME_ELAPSED, RING, query);
        fprintf(stderr, "driver %s | %s | %s\n", SDL_GetCurrentVideoDriver(),
                glGetString(GL_RENDERER), glGetString(GL_VERSION));
    } else {
        glEndQuery(GL_TIME_ELAPSED);
        cpu[n] = ms(CLOCK_PROCESS_CPUTIME_ID) - cpu0;
        wall[n] = ms(CLOCK_MONOTONIC) - wall0;
        n++;
    }
    real(w);
    if (n >= RING - 1) take(n - (RING - 1));    // no more than 3 frames ahead
    cpu0 = ms(CLOCK_PROCESS_CPUTIME_ID);
    wall0 = ms(CLOCK_MONOTONIC);
    glBeginQuery(GL_TIME_ELAPSED, query[n % RING]);
}
static int less(const void *a, const void *b) {
    double d = *(const double *)a - *(const double *)b; return d < 0 ? -1 : d > 0; }
void SDL_DestroyWindow(SDL_Window *w) {
    static void (*real)(SDL_Window *);
    real = (void (*)(SDL_Window *))dlsym(RTLD_NEXT, "SDL_DestroyWindow");
    int done = n - (RING - 1), from = done / 10, k = done - from;
    double *all[3] = { cpu, wall, gpu };
    const char *name[3] = { "cpu", "wall", "gpu" };
    for (int i = 0; i < 3 && k > 0; i++) {
        qsort(all[i] + from, k, sizeof(double), less);
        fprintf(stderr, "%s median %.2f ms, 95th %.2f ms, of %d frames\n", name[i],
                all[i][from + k / 2], all[i][from + k * 95 / 100], k);
    }
    real(w);
}
"""

# A grid of 50 by 100 corners is a monster; the level is 2,900 small squares.
BENCH_VS = """#version 450
layout(location = 0) in vec4 p;
layout(location = 1) in vec2 st;
layout(location = 2) in vec3 n;
layout(location = 5) in vec4 col;
uniform vec4 v[64];
out vec2 uv; out vec4 c; out vec3 dn;
void main() {
    gl_Position = vec4(p.xy * v[0].zw + v[0].xy, p.z + v[1].x, 1.0);
    uv = st; c = col; dn = n;
}
"""
BENCH_FS = """#version 450
in vec2 uv; in vec4 c; in vec3 dn;
uniform vec4 v[64];
layout(binding = 0) uniform sampler2D diffuse;
layout(binding = 1) uniform sampler2D bump;
layout(binding = 2) uniform sampler2D gloss;
out vec4 o;
void main() {
    vec3 n = normalize(texture(bump, uv).xyz * 2.0 - 1.0 + dn);
    float l = max(dot(n, normalize(v[2].xyz)), 0.0);
    o = texture(diffuse, uv) * c * (v[3] + l) + texture(gloss, uv) * pow(l, 16.0);
}
"""


def bench_program(width, height, frames, vectors):
    a, b, e = 0, len(BENCH_VS), len(BENCH_VS) + len(BENCH_FS)
    extra = "".join(f", Value {{ v: 0.1f }}" for _ in range(4 * vectors - 16))
    return PRELUDE + f"""
fn grid(shift: f32) -> list<Corner>
    ensures len(result) == 5000
    uses {{ clock.deadline }}
{{
    let out: list<Corner> = [];
    let i: u32 = 0;
    let x = 0.0f;
    let y = 0.0f;
    while i < 5000
        invariant i <= 5000, len(out) == i
        decreases 5000 - i
    {{
        out = append(out, corner(x + shift, y, 0.5f, x, y, 4294967295));
        x = x + 1.0f / 49.0f;
        if i % 50 == 49 {{ x = 0.0f; y = y + 1.0f / 99.0f; true }} else {{ true }};
        i = i + 1
    }};
    out
}}

fn strips() -> list<Index>
    ensures len(result) == 29106, all j in result :: j.n < 5000
    uses {{ clock.deadline }}
{{
    let is: list<Index> = [];
    let q: u32 = 0;
    while q < 4851
        invariant q <= 4851, len(is) == q * 6, all j in is :: j.n < 5000
        decreases 4851 - q
    {{
        let r = q / 49;
        let a = r * 50 + q % 49;
        if a + 51 < 5000 {{
            is = append(is, Index {{ n: a }});
            is = append(is, Index {{ n: a + 1 }});
            is = append(is, Index {{ n: a + 51 }});
            is = append(is, Index {{ n: a }});
            is = append(is, Index {{ n: a + 51 }});
            is = append(is, Index {{ n: a + 50 }})
        }} else {{
            is = append(is, Index {{ n: 0 }});
            is = append(is, Index {{ n: 0 }});
            is = append(is, Index {{ n: 0 }});
            is = append(is, Index {{ n: 0 }});
            is = append(is, Index {{ n: 0 }});
            is = append(is, Index {{ n: 0 }})
        }};
        q = q + 1
    }};
    is
}}

fn main() -> u8
    uses {{ canvas.canvas, io.read, clock.deadline }}
{{
    let xs = read_all().bytes;
    if len(xs) >= {e} {{
        let c = open({width}, {height}, false);
        program(c, xs, {a}, {b}, {e});
        let ids: list<Index> = [];
        let n: u32 = 0;
        while n < 64
            invariant n <= 64, len(c.kept.textures) == n, len(ids) == n,
                      all j in ids :: j.n < n, c.kept.programs == 1,
                      len(c.kept.meshes) == 0, c.width == {width}, c.height == {height}
            decreases 64 - n
        {{
            let t = texture(c, Texture {{ width: 256, height: 256, levels: 9,
                                         form: Dxt1, cube: false }}, true, true);
            if {e} + 32768 <= len(xs) {{
                send(c, t, 0, 0, Side(256), Side(256), xs, {e})
            }} else {{ true }};
            ids = append(ids, Index {{ n: t }});
            n = n + 1
        }};
        let m: u32 = 0;
        while m < 50
            invariant m <= 50, len(c.kept.meshes) == m, len(c.kept.textures) == 64,
                      all j in 0 .. m :: c.kept.meshes[j].corners == 5000,
                      all j in 0 .. m :: c.kept.meshes[j].indices == 29106,
                      c.kept.programs == 1, c.width == {width}, c.height == {height}
            decreases 50 - m
        {{ mesh(c, grid(0.0f), strips()); m = m + 1 }};
        let q: u32 = mesh(c, square(0.0f, 0.0f, 1.0f, 1.0f, 0.5f, 4294967295), facing());
        let k = plain(); k.depth = Nearer; k.hides = true;
        let lit = plain(); lit.source = One; lit.under = One; lit.depth = Same;
        let f: u32 = 0;
        let shift = 0.0f;
        while f < {frames}
            invariant f <= {frames}, len(c.kept.meshes) == 51, len(c.kept.textures) == 64,
                      all j in 0 .. 50 :: c.kept.meshes[j].corners == 5000,
                      all j in 0 .. 50 :: c.kept.meshes[j].indices == 29106,
                      c.kept.meshes[q].indices == 6, q == 50, c.kept.programs == 1,
                      len(ids) == 64, all j in ids :: j.n < 64,
                      c.width == {width}, c.height == {height}
            decreases {frames} - f
        {{
            shift = shift + 0.001f;
            if shift > 0.01f {{ shift = 0.0f; true }} else {{ true }};
            let i: u32 = 0;
            while i < 50
                invariant i <= 50, len(c.kept.meshes) == 51, len(c.kept.textures) == 64,
                          all j in 0 .. 50 :: c.kept.meshes[j].corners == 5000,
                          all j in 0 .. 50 :: c.kept.meshes[j].indices == 29106,
                          c.kept.meshes[q].indices == 6, q == 50, c.kept.programs == 1,
                          c.width == {width}, c.height == {height}
                decreases 50 - i
            {{ move(c, i, grid(shift)); i = i + 1 }};
            clear(c, true, true, true);
            // The level: 1,450 squares, each once for depth and once lit.
            // Then the monsters, the same way: 3,000 draws in all.
            let d: u32 = 0;
            while d < 2900
                invariant d <= 2900, len(c.kept.meshes) == 51, len(c.kept.textures) == 64,
                          c.kept.meshes[q].indices == 6, q == 50, c.kept.programs == 1,
                          len(ids) == 64, all j in ids :: j.n < 64,
                          all j in 0 .. 50 :: c.kept.meshes[j].corners == 5000,
                          all j in 0 .. 50 :: c.kept.meshes[j].indices == 29106,
                          c.width == {width}, c.height == {height}
                decreases 2900 - d
            {{
                let j = d % 1450;
                let at: list<Value> = [
                    Value {{ v: f32(j % 58) / 29.0f - 1.0f }},
                    Value {{ v: f32(j / 58) / 12.5f - 1.0f }},
                    Value {{ v: 0.08f }}, Value {{ v: 0.14f }},
                    Value {{ v: f32(j % 7) / 100.0f }}, Value {{ v: 0.0f }},
                    Value {{ v: 0.0f }}, Value {{ v: 0.0f }},
                    Value {{ v: 0.3f }}, Value {{ v: 0.4f }}, Value {{ v: 0.8f }}, Value {{ v: 0.0f }},
                    Value {{ v: 0.2f }}, Value {{ v: 0.2f }}, Value {{ v: 0.2f }}, Value {{ v: 1.0f }}{extra}];
                let with: list<Index> = [ids[d % 64], ids[(d + 1) % 64], ids[(d + 2) % 64]];
                let look = if d < 1450 {{ k }} else {{ lit }};
                draw(c, q, 0, 6, 0, look, at, with);
                d = d + 1
            }};
            let g: u32 = 0;
            while g < 100
                invariant g <= 100, len(c.kept.meshes) == 51, len(c.kept.textures) == 64,
                          all j in 0 .. 50 :: c.kept.meshes[j].corners == 5000,
                          all j in 0 .. 50 :: c.kept.meshes[j].indices == 29106,
                          c.kept.meshes[q].indices == 6, q == 50,
                          c.kept.programs == 1, len(ids) == 64, all j in ids :: j.n < 64,
                          c.width == {width}, c.height == {height}
                decreases 100 - g
            {{
                let j = g % 50;
                let at: list<Value> = [
                    Value {{ v: f32(j % 10) / 5.0f - 1.0f }},
                    Value {{ v: f32(j / 10) / 2.5f - 1.0f }},
                    Value {{ v: 0.18f }}, Value {{ v: 0.38f }},
                    Value {{ v: -0.2f }}, Value {{ v: 0.0f }},
                    Value {{ v: 0.0f }}, Value {{ v: 0.0f }},
                    Value {{ v: 0.3f }}, Value {{ v: 0.4f }}, Value {{ v: 0.8f }}, Value {{ v: 0.0f }},
                    Value {{ v: 0.2f }}, Value {{ v: 0.2f }}, Value {{ v: 0.2f }}, Value {{ v: 1.0f }}{extra}];
                let with: list<Index> = [ids[g % 64], ids[(g + 1) % 64], ids[(g + 2) % 64]];
                let look = if g < 50 {{ k }} else {{ lit }};
                draw(c, j, 0, 29106, 0, look, at, with);
                g = g + 1
            }};
            show(c);
            f = f + 1
        }};
        close(c);
        0
    }} else {{ 2 }}
}}
"""


def bench(frames=300):
    import random
    r = random.Random(1)
    data = (BENCH_VS + BENCH_FS).encode() + r.randbytes(32768)
    with tempfile.TemporaryDirectory() as d:
        shim = os.path.join(d, "shim.so")
        subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-x", "c", "-", "-o", shim,
                        "-lGL", "-lSDL2"], input=SHIM, text=True, check=True)
        for vectors in (4, 64):
            path = os.path.join(d, f"bench{vectors}.hew")
            exe = path[:-4]
            with open(path, "w", encoding="utf-8") as f:
                f.write(bench_program(1920, 1080, frames, vectors))
            t = time.time()
            hewc.build(path, "main", exe)
            print(f"proved and compiled in {time.time() - t:.0f} s", flush=True)
            env = quiet()
            env["LD_PRELOAD"] = shim
            print(f"1920x1080, 3000 draws of 3 textures and {vectors} vectors, "
                  f"50 moves of 5000 corners:", flush=True)
            r = subprocess.run([exe], input=data, env=env, capture_output=True,
                               check=True)
            print(r.stderr.decode(), end="")


def main(argv):
    if argv[1:] == ["bench"]:
        bench()
        return 0
    wrong = []
    count = 0

    def case(name, ok, detail=""):
        nonlocal count
        count += 1
        if not ok:
            wrong.append(name)
        if not ok or "-v" in argv:
            print(("ok   " if ok else "FAIL ") + name
                  + ("" if ok else ": " + str(detail)), flush=True)
    check(case)
    print(f"{count - len(wrong)} of {count} passed")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
