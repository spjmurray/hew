# Duke Nukem 3D in hew — the brief

Paste this into a fresh session running on the machine that has the
repo, the Duke3D source and a shareware `DUKE3D.GRP`.

---

You are building a Duke Nukem 3D engine in **hew**, a
verification-oriented language in this repository. Read `CLAUDE.md`
first — it is the law, not a style guide — then `docs/GUIDE.md`, which
is how to write hew. Do not read `docs/DESIGN.md`; it is 130 KB of
design reasoning and it is not a reference.

Then read `examples/synth/HANDOVER.md`. It is the record of a long
session building the audio half of this, and it will save you
rediscovering a dozen things the hard way.

## What already exists

`examples/synth/midi.hew` is a proved SoundFont renderer: MIDI in,
16-bit stereo PCM out, 99 declarations, 0 static errors, the only
trusted things in it `read` and `write`. It handles EMIDI, which Duke's
own music files need — they hold one arrangement per sound card and a
player that ignores controllers 110 and 111 sounds all of them at once.
It runs at about 32x realtime.

`examples/synth/mix/` is the production chain that made it stop
sounding like 1996: per-stem EQ, compression, saturation, transient
shaping, convolution reverb, bus glue and limiting. Currently Python.
**It is the single thing that made the audio acceptable**, and porting
it into hew is part of this job, not an afterthought.

## The goal, staged

A full port is months, so build it so there is something real at every
stage and nothing is thrown away.

1. **Asset parsing.** `GRP` archive, `ART` tiles, `MAP` levels,
   `palette.dat`. No graphics yet — parse and report. This is where
   the proof is genuinely valuable, and the reason is below.
2. **Audio, live.** Wire the existing renderer to the music in the GRP,
   port the mix chain into hew, and make it realtime. You will have the
   game's soundtrack playing before you have a pixel, and it will
   already be the best-sounding part.
3. **The renderer.** Bind OpenGL, walk the sectors, draw the world.
4. **Movement and collision**, then the game.

## Decisions already made — do not relitigate without new evidence

**Fixed point, no float.** The language has no float and that is a
decision in the ledger, not a gap. Sector traversal and collision are
sign-of-dot-product, which is *exact* in fixed point and inexact in
float — the classic "point lands exactly on the plane" bugs in every
BSP engine are float artefacts. Use `i32`/`i64` with the scale in the
type. The obligation "this dot product cannot overflow for any point
inside the map bounds" is real, provable, and is a thing no original
port had.

**Asset parsing is where proof pays.** Malformed `WAD`, `PAK` and `GRP`
files have been producing heap overflows in game engines for thirty
years. hew already owes `i < len(xs)` on every single index. A loader
that cannot be made to read out of bounds by *any* input file is a real
claim with real value, and it is the honest headline for this project.

**Bind about twenty GL calls with real contracts, not `gl.h`.**
`CLAUDE.md` says the trusted set only ever shrinks. Transliterating a
few hundred entry points would make the project's attack surface mostly
GL. A `glDrawArrays` that owes `count * stride <= len(buffer)` is an
obligation; one that owes nothing is a hole wearing a signature. The GL
state machine also suits linear types: a buffer you have not uploaded
to is one you cannot draw from, and that is expressible.

**`std/io` is bytes on stdin and stdout and nothing else.** A
framebuffer, input events and an audio sink each need new trusted
functions. Each one is a permanent addition to the attack surface, so
add them deliberately and keep them small.

## Things the language will do to you

All of these cost time tonight. They are in the handover with more
detail.

- A game loop is `while true`, and **law 12 says every back-edge owes a
  measure**. Use `within` and a budget, with `Interrupted` as an honest
  exit. Do not fight this.
- **Law 14: no function values.** Entity behaviour tables and opcode
  dispatch are the normal idiom for this kind of engine and they are
  banned. Everything is a `match`. Plan the entity system around that
  from the start rather than discovering it late.
- **A field write forgets the whole record.** Put sizes and ranges in
  the type's `where` so each write re-establishes them.
- **Arms of an `if` ending in assignments of different types do not
  agree.** Flatten to statement-level one-armed `if`s.
- **A `requires` may not divide by a non-literal.** Callers divide and
  pass the product.
- **u32 and i32 do not widen into each other.** Crossing is a
  construction.
- **When a contract comes back UNKNOWN, split the function.** It worked
  four times out of four.

## How to tell whether it is right

Not by ear and not by aggregate statistics. For anything with a
reference implementation — and Duke has one, in GPL source — compare
**per unit**, not in aggregate. One sweep comparing 128 instruments
individually found a bug that four rounds of whole-piece tuning had
missed, because an average cannot see one part in seventeen being
wrong. The same logic applies to sectors, sprites and collision cases.

Commit on any positive progress; do not hold work back for review.

## Assets and the law

The game's source is GPL; the engine's has Ken Silverman's own licence
(`LICENCE.md`). The **shareware** episode's `DUKE3D.GRP` was distributed freely and is the data to develop against; the Atomic
Edition GRP is not. Put no game data in the repository — not the GRP,
not art, not music. The music files in the GRP are EMIDI, composed by
Lee Jackson and Bobby Prince on Roland GM hardware, so General MIDI is
the authentic target, not the AdLib OPL3 most people remember.

## What not to do

Do not go looking for sample libraries to make the music sound better.
That was tried: several gigabytes of real CC0 instruments were
downloaded and the entire open catalogue has **no distorted guitar**,
which is the sound the game is built on. The answer was never better
samples, it was the mix chain. Read the handover before spending a day
on this.

---

Start with stage 1. Report what the GRP contains before writing a line
of the renderer.
