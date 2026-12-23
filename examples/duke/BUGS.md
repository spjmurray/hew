# Bugs found along the way

A ledger. Each line is a fault in code that was here, or in the original
game, before this work touched it: not one this work made and fixed. "How" is
what showed it, since a fault nobody can reproduce is a rumour.

## In hew

| # | Where | Fault | How | State |
|---|---|---|---|---|
| 1 | `interpreter/hewmod.py` | The loader renames a declaration whose name clashes between modules, and renamed locals of that name with it, so a program could be refused or mean something else | two modules, one with a local named after the other's function | fixed, two tests |
| 7 | `interpreter/hewmod.py` | A sum type's constructors were never told apart between modules, though the loader said they were: with an `Other` in each of two, whichever was declared last was both | the player uses `grp` and `strip` together | fixed, three tests |

## In `examples/synth/midi.hew`

The offline renderer. The live one in this directory does not share these.

| # | Fault | How | State |
|---|---|---|---|
| 2 | Stops at the first instrument zone that matches, so a sample recorded as a left and a right plays one side | reading `region`; the sweep's `side` column checks the new lookup | open |
| 3 | Always plays drum kit 0, though GRABBAG and SNAKE1 ask for 16 and STALKER for 8 | tally of program changes on channel 10 | open |
| 4 | Pitch bends are ignored; STREETS has 1,172 | tally of events | open |
| 5 | Volume, expression and pan are read when a note starts and never again; SNAKE1 moves volume 6,555 times | tally of events | open |
| 6 | A font's modulators are ignored; MuseScore's has 2,488, 272 of them replacing how velocity becomes loudness | tally of `imod` and `pmod` | open |

## In Duke Nukem 3D and Build

None yet.
