# The synthesiser: where it stands, and what bit me

Written at the end of a long session, for whoever picks this up — most
likely a fresh session on Simon's laptop with no memory of any of it.

## What exists

`examples/synth/midi.hew` is a SoundFont renderer, proved end to end.
99 declarations, 0 static errors, and the only trusted things in it are
`read` and `write`. It parses Standard MIDI Files, walks a SoundFont
down from preset through instrument to sample, and renders 16-bit
stereo PCM. Two minutes of 17-track audio in about four seconds, which
is 32x realtime.

```sh
python3 interpreter/hewc.py examples/synth/midi.hew main /tmp/hsynth
python3 examples/synth/pack.py song.mid bank.sf2 > /tmp/s.bin
/tmp/hsynth < /tmp/s.bin > /tmp/out.pcm
ffmpeg -f s16le -ar 44100 -ac 2 -i /tmp/out.pcm out.wav
```

`examples/synth/mix/` is the part that is not synthesis: `split_stems.py`
cuts a MIDI into one file per channel, `chain.py` holds the processors
(EQ, compression, saturation, transient shaping, Haas decorrelation,
convolution reverb, limiting) and `grabbag.py` is a worked mix session.
Those three are Python and want numpy, scipy and ffmpeg.

`examples/synth/sfzpack.py` packs a MIDI, an SFZ instrument and its
samples into one stream. The hew side that would read it is NOT
written. See "the SFZ detour" below before starting it.

## The one thing worth knowing

**A General MIDI render is a raw, unmixed multitrack, and no amount of
work on the synthesiser makes it sound like a record.**

Hours went into closing the gap to FluidSynth, and every measurement
said the two were close, and they were. The verdict stayed "sounds like
a 90s synthesiser" — including when FluidSynth itself was what was
being judged. Rendering one stem per channel and putting them through
EQ, compression, saturation, a real room and a bus chain is what
finally landed. Stereo width went 0.099 to 0.481 on the same ten
seconds, denser and louder at the same peak, and that was the first
version Simon liked.

If something sounds wrong, ask whether it is a synthesis problem or a
production problem before touching the renderer.

## How to find a fault in it

Not by ear, and not by aggregate statistics. Four rounds of tuning
against spectral centroid, crest factor and stereo width all read
"close" while the thing sounded terrible, because an average over two
minutes cannot see one instrument in seventeen being wrong.

**Render one note on each of the 128 programs, through this and
through FluidSynth, and compare per instrument.** That found the real
bug in a single pass after four failed guesses. The levels spanned
0.01x to 2.9x; the pattern — struck and plucked sounds too quiet,
sustained ones too loud — named the cause immediately.

The bug: timecents above 4800 were refused as out of range and
silently replaced with a one-second fallback. FluidR3's piano has a
29-second decay and its jazz guitar 40. Every long natural decay in
the font was being cut to a second, and on a rock arrangement that is
most of the music.

## Faults found tonight, in case they recur

- **Nearest-neighbour resampling** is a free aliasing generator. Linear
  interpolation moved the spectral centroid from 4754 Hz to 2789. This
  was the single biggest tonal fault.
- **Global zones.** A zone naming no sample is global and its
  generators are the defaults for every zone after it. FluidR3's
  strings keep decay, sustain, release, attenuation AND filter cutoff
  there. Ignoring them left every instrument on this player's
  fallbacks.
- **Envelopes are linear in decibels, not amplitude.** A release time
  is how long a hundred-decibel fall takes. Ramping amplitude linearly
  over it leaves a note audible for three seconds where you hear a
  third of one.
- **sustainVolEnv is centibels**, like initialAttenuation. Mapping it
  linearly made a typical 200 cB — a tenth of peak — come out at four
  fifths, so nothing decayed and seventeen tracks of it was a wall.
- **Preset zones are often velocity splits** (generator 44), not
  layers. Playing them all at once is ten voices where there should be
  one.
- **Expression (controller 11) is where a piece's dynamics live.**
  Grabbag uses it 448 times. It is currently read at note-on only, not
  tracked through a note, and that is the largest remaining gap.
- **EMIDI.** Apogee's MIDI files hold several arrangements at once, one
  per sound card, and controllers 110 and 111 select which tracks
  belong to which. A player that ignores them sounds every arrangement
  simultaneously. Duke Nukem 3D's own files are EMIDI. The rule is
  implemented here and came out of `midi.c` in the Duke source.

## What the language taught, repeatedly

- **A `requires` may not divide by a non-literal.** A specification has
  to be defined on every input. Callers divide, where the record size
  IS a literal, and pass the product.
- **u32 does not widen to i32, nor i32 to u32.** Crossing is a
  construction like any other narrowing.
- **Arms of an `if` that end in assignments of different types do not
  agree.** This came up five or six times. Flattening to statement-level
  one-armed `if`s is the fix every time.
- **A search loop that assigns from a call must carry that call's
  result bound as an invariant**, or the bound is lost at the back edge.
- **A field write forgets the whole record.** Put sizes and ranges in
  the type's `where` so every write re-establishes them.
- **When a contract comes back UNKNOWN, split the function.** This
  happened four times — `event`, `voice`, `channel`, and the envelope —
  and splitting landed the proof every time. An earlier session had
  concluded that the guide's advice to extract never helped. That
  conclusion was wrong; the guide is right.

## The SFZ detour, and why it is probably a dead end

Several gigabytes of real recorded instruments were downloaded from
`github.com/sfzinstruments` — Naked Drums, Black and Blue Basses, Black
and Green Guitars, all CC0 or royalty-free. They sound like real
instruments because they are.

It still does not solve Duke. Those are single-instrument libraries,
not General MIDI, and the entire open catalogue has **no distorted
guitar** — the one sound the game is built on. Grabbag is 1241 notes of
distortion guitar across three channels. The clean guitars plus an amp
simulation is a real option, since the guitar parts are power chords
(max two or three notes at a time), but it is a per-track mapping job,
not a bank.

Naked Drums is FLAC, which would need a decoder; the rest are 24-bit
WAV.

## What I would do next

1. **Expression through a note, not at note-on.** 448 events in one
   file. Biggest remaining gap in the renderer.
2. **The SoundFont's low-pass filter** (generator 8). Ignored entirely
   at the moment, so everything is brighter and harder than the font
   asks for. This is also the fixed-point filter-stability problem
   worth proving: a biquad whose poles leave the unit circle rings
   forever.
3. **Port the mix chain into hew.** All of it is ordinary integer DSP
   and all of it has real obligations. It is the best argument yet for
   why proving arithmetic matters.
4. **Realtime.** Three things in the chain are offline-only and each
   has a known realtime form: convolution over the whole buffer becomes
   partitioned convolution, look-ahead limiting becomes a short fixed
   delay, and `filtfilt` becomes a one-pass filter. The synthesis is
   already 32x realtime, so there is room.

## Assets

Nothing copyrighted is in this repo and nothing should be. The
soundfonts come from Ubuntu packages — `fluid-soundfont-gm` (148 MB)
and `musescore-general-soundfont-lossless` (489 MB), which is the
better of the two. Grabbag's MIDI is Lee Jackson's own release, free
for personal non-commercial use, and any posting of a derivative work
has to carry:

    Grabbag (Duke Nukem Theme) - composed by Lee Jackson
    Copyright (c)1995 Lee Jackson. All rights reserved.
