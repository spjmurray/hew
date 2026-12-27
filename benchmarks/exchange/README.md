# How hew does against C, Rust and Go

One task, a matching engine for a stock exchange, written from nothing and then
changed by somebody else, 25 December 2026, and timed on the 27th. In short:

- **From nothing**: C was quickest to write. hew was level with Rust and Go,
  from a manual, and used the most tokens.
- **Changing it**: hew was quickest, by a little, once.
- **Mistakes and resilience**: a draw. Nobody finished with a bug that we found.
- **Speed**: hew's second is level with the quicker C, and its first with
  Rust. Once changed it is just behind C and ahead of the rest.
- **Memory**: level on ordinary trading, and the most of the four with a million
  prices.

## What was asked, and how it was judged

| criterion | how it was measured |
|---|---|
| quick to write | minutes, and tokens, until the agent said it was done |
| mistakes on the way | builds or checks that failed |
| mistakes at the end | hidden tests failed, then differences from the model on random input |
| resilience | crashes, hangs over 10 s, memory out of bounds and silent wrong answers on hostile input: cut and garbage messages, the largest numbers, ids chosen to collide, a million orders at one price, a million prices, floods |
| speed and memory | wall time and peak on 5,000,000 messages, and on a million prices |

- Twelve fresh agents of one model, Claude Opus 5.6, an hour's limit each. Two a
  language wrote it from `SPEC.md`. One a language then changed the second of
  those to do what `change/CHANGE.md` says: two new kinds of order.
- They were given sample answers, and the language's standard library. hew's
  were given `GUIDE.md` and `LIBRARY.md`, as at 4eff365.
- Specifications, models and tests were pushed before any agent began: b3bb058
  and b286f9d. Nothing was mended afterwards.

**The writing is not like for like.** The model has read a great deal of C, Rust
and Go, and had never seen hew.

## From nothing

| | minutes | tokens | failed builds or checks | hidden tests, of 51 |
|---|---|---|---|---|
| C | 7.5, 8.9 | 68k, 71k | 0, 0 | 51, 51 |
| hew | 12.3, 9.8 | 101k, 96k | 5, 5 | 51, 51 |
| Rust | 14.1, 12.9 | 85k, 84k | 0, 0 | 51, 51 |
| Go | 10.5, 17.6 | 77k, 88k | 0, 0 | 51, 51 |

## Changing what somebody else wrote

| | minutes | tokens | failed builds | hidden tests, of 82 |
|---|---|---|---|---|
| hew | 4.3 | 85k | 1 | 82 |
| C | 4.6 | 67k | 0 | 82 |
| Rust | 5.2 | 73k | 0 | 82 |
| Go | 6.5 | 72k | 0 | 82 |

The 82 have the first task's hidden tests among them, so none broke what worked.

## How they perform

Seconds and peak MB, best of five, i7-1270P, on its fast cores held at 2.2 GHz,
with hew's first compiled at b90011e, its others at 9b4016a, and no engine edited
since it was judged. The first four rows are the engines from nothing, both attempts, and the last four
are the changed ones.

| | 5,000,000 messages | MB | a million prices | MB |
|---|---|---|---|---|
| C | 0.74, 0.60 | 14, 13 | 0.36, 0.48 | 70, 77 |
| Rust | 0.67, 0.72 | 14, 13 | 0.57, 0.46 | 72, 76 |
| hew | 0.69, 0.58 | 14, 20 | 0.78, 0.46 | 82, 103 |
| Go | 0.93, 0.83 | 16, 17 | 0.59, 0.44 | 86, 54 |
| C, changed | 0.65 | 12 | 0.50 | 84 |
| Rust, changed | 0.78 | 13 | 0.47 | 76 |
| hew, changed | 0.66 | 22 | 0.47 | 121 |
| Go, changed | 0.98 | 19 | 0.52 | 66 |

hew's first keeps its prices in an `ordered`, and its second in a heap with a
`map`, since an exchange mostly wants the best price alone. `ordered` was made
quicker because of this, twice: on a million prices, 0.73 s to 0.57 at full
clock, and then 0.95 to 0.78 at 2.2 GHz. All but its searching takes 0.45 s, so no tree
would bring it level with C's first, which looks prices up a batch at a time.
[`docs/MAP.md`](../../docs/MAP.md) has `ordered` against the maps of Rust and
C++.

`python3 benchmarks/record.py --show` has the timings of record for the 5,000,000
messages. They leave out memory, which was less than the recorder's own.

## What it does not show

- **That hew leads to fewer mistakes.** Nobody made one that lasted: beyond the
  tests, no engine differed from the model on 4,000 random inputs, nor on 6,000
  after the change, and C's ran those under the address and undefined-behaviour
  sanitizers. The task was too easy to tell them apart.
- **An order of languages.** Two attempts and one are too few, and the change was
  within two and a half minutes from first to last.
- **That hew's engines match orders rightly.** What is proved is bounds, overflow
  and termination. The rest is tested, as for the others.
- **Anything about networks, threads or programs of any size.**
- One author wrote the specification, the model and the tests.

What the prover did refuse that would have been a wrong answer: "duplicate"
packed into a `u64`, which holds eight letters.

**A weakness that no test looks for**: hew's first has its own hash of ids, with a
fixed seed, because its author found no source of randomness. Whoever works out
ids that collide under it could slow it down.

## To do it again

    python3 benchmarks/exchange/cases.py DIR
    python3 benchmarks/exchange/model.py < DIR/NAME.in > DIR/NAME.out     # each
    python3 benchmarks/exchange/judge.py DIR EXE
    benchmarks/exchange/entries/build.sh RIVALS
    python3 benchmarks/record.py --rivals RIVALS exchange exchange-changed

`change/` has its own `cases.py` and `model.py`. The engines are in `entries/`.
