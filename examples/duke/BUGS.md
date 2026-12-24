# Bugs found along the way

A ledger. Each line is a fault in code that was here, or in the original
game, before this work touched it: not one this work made and fixed. "How" is
what showed it, since a fault nobody can reproduce is a rumour.

## In hew

| # | Where | Fault | How | State |
|---|---|---|---|---|
| 1 | `interpreter/hewmod.py` | The loader renames a declaration whose name clashes between modules, and renamed locals of that name with it, so a program could be refused or mean something else | two modules, one with a local named after the other's function | fixed, two tests |
| 7 | `interpreter/hewmod.py` | A sum type's constructors were never told apart between modules, though the loader said they were: with an `Other` in each of two, whichever was declared last was both | the player uses `grp` and `strip` together | fixed, three tests |
| 8 | `interpreter/hewmod.py` | Likewise a constructor and a type: with `type Short = i32 where ...` in one module and `\| Short` in another, the first module's `Short(x)` meant the second's | the loader's `Opened` with `bytes.hew` | fixed, two tests |
| 9 | `interpreter/hewmod.py` | What a constructor holds was never renamed, so `Loaded(Map)` named no type once two modules each had a `Map` | `map.hew` with `grp.hew`, once 8 was fixed | fixed, one test |
| 21 | `interpreter/hewtype.py`, `hewvc.py` | **Unsound.** An `if` or a `match` was taken to be of its first arm's type, so a value nobody had checked passed for a refined one: `take(if c { two } else { any })` proved | a false program written to test another change | fixed, `tests/unsound/merged_type.hew` and nine more |
| 22 | `interpreter/hewvc.py` | What a callee had been lent was put back, and the `where` of what held it owed, before what the callee promised was known, so a true program could be refused | `spawn.hew`, moving a floor | fixed, two tests |
| 23 | `interpreter/hewrun.py` | An index out of range in a program nobody had proved ended the interpreter with Python's own error and not a trap | the false program above | fixed, by the same test |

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

Line numbers are the released source's `ENGINE.C`. "Shown" is by running the
original and this side by side, as `movecheck.py` does; "read" is from the
source alone.

| # | Where | Fault | How |
|---|---|---|---|
| 10 | `clipmove`, 5283 and 5287 | Which way a step runs along a wall is worked out by `dmulscale6`, which keeps 32 bits of a product that needs more. In a corner, a step of over 512 units can take the wrong sign and slide on through the turn | shown: 1.4% of 120,000 random moves end elsewhere, none of them from shorter steps; with that one product in 64 bits every one ends where it does here |
| 11 | `pushmove` | Every other pass goes round a sector's walls backwards, from one past the last to one short of the first, so it tests a wall of the next sector and never its own first | read, and kept here: with it, every push ends in the same place |
| 12 | `pushmove` | A push that leaves the map sets the sector to -1 and goes round again, reading `sector[-1]` | shown: 345 of 120,000 |
| 13 | `addclipline`, 5021 | Writes to `clipit[512]` and never asks whether it is full. `clipsectorlist[512]` is the same | read |
| 14 | `loadboard`, 1935 | Reads as many sectors, walls and sprites as the file claims into arrays of 1024, 8192 and 4096, then follows whatever links they hold | read |
| 15 | `drawrooms` | Leaves part of the picture undrawn when the eye is somewhere the walls do not enclose | shown: `framecheck.py`'s poses, E1L4 |
| 16 | `processinput`, the step sounds | An `else` under the wrong `if`: off the ground, the flag that a step has sounded is never put down again, so the first step after a jump can be silent | shown: `walkcheck.py` parts from it otherwise, and it is kept here |
| 17 | `GAMEDEF.C`, `include` | A script that includes itself is read again for ever, each time in new memory | read; `con.hew` stops at two hundred deep |
| 18 | `GAMEDEF.C`, 854 and 913 | `actorscrptr[picture]` is written with whatever number the script gives | read |
| 19 | `GAMEDEF.C`, 1223 and 1251 | A quotation or sound numbered too high is reported and then written all the same, past the end of its array | read |
| 20 | `GAMEDEF.C`, words and labels | Copied into fixed buffers with no regard for how long they are | read |
| 24 | `PREMAP.C`, 853 | `wall->cstat` where `wal->cstat` was meant: a wall with a fan on it is never made solid, and the first wall of the map is, once for each | shown: kept here, and all six levels start out the same |
| 25 | `GAME.C`, `spawn`, effector 17 | A lift looks for the next floor up and the next ceiling down, and reads `sector[-1]` if there is none | read |
| 26 | `GAME.C`, `spawn`, `CRANE` | Takes three places in a table of 2048 without asking whether they are there; the effectors beside it do ask | read |
