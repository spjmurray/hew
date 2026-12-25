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
| 46 | `interpreter/hewborrow.py` | **Unsound.** Only parameters were followed, so a linear value made in a function, or handed back to it, could be lost or released twice; and reading a field of one counted as consuming it. The compiler trusts this check, so the C did the same | a test that a speaker left on is refused, which it was not | fixed: `tests/unsound/lost_local.hew`, `spent_local.hew` and thirty-eight more |
| 47 | `interpreter/hewrun.py` | The interpreter, which should have trapped on those, never charged a caller for what a call handed back | the same | fixed, by the same tests |
| 48 | `interpreter/hewtype.py` | What a `raise` carries was never typed: it could be missing, misnamed or of another type and the program still prove, and then stop where it was caught | the tests for 46, one of which raises with a linear value | fixed, eight tests |
| 59 | `interpreter/hewrun.py` | A name declared twice in one file was not refused: the second took the first's place and nothing said so. A second `Number` in `load.hew` made every level's index unprovable | the proof of the game, where eight things that were plainly so were refuted | fixed, ten tests |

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
| 27 | `SECTOR.C`, `doanimations`, 287 | A movement that ends is replaced by the last in the list, and what follows asks about the one moved in, not the one that ended, so a door's closing sound can hang on another door | read, and kept here |
| 28 | `SECTOR.C`, `operatesectors`, 824 | `animategoal[sn]`: a list of movements indexed by a sector's number, so a door in a high sector reads past the end of it | read |
| 29 | `SECTOR.C`, `operatesectors`, 756 to 856 | Six uses of `sector[nextsectorneighborz(...)]` with no check for the -1 it gives when there is none; the lifts just above do check | read |
| 30 | `SECTOR.C`, `operateforcefields` | Counts down from `numanimwalls`, so it starts one past the last | read |
| 31 | `ACTORS.C`, `movefta`, 924 | Finds the monster's sector from the player's place: `px, py` where `sx, sy` was worked out for it two lines before | read, and kept here |
| 32 | `GAME.C`, `lotsofcolourglass` | Uses `sector[sect]` though `sect` starts at -1 and stays so if the glass is outside the map | read |
| 33 | `ACTORS.C`, `hitradius` | `updatesector(x1, y1, &sect)` the first time round reads `sect` before anything has set it | read |
| 34 | `SECTOR.C`, `checkhitsprite`, 2366 | The hardest skills make a monster's shot half as strong again, after its strength has been counted | shown: kept here, skills 3 and 4 agree |
| 35 | `PLAYER.C`, the knee, 473 | Kicking water gives the splash a speed and then moves the player | read, and kept here |
| 36 | `SECTOR.C`, `checkhitsprite`, 2365 | `sprite[hittype[i].owner]` where the owner can be -1 | read |
| 37 | `ACTORS.C`, `ceilingspace` and `floorspace`, 102 | Whether a floor is open sky is asked of the ceiling's palette | read, and kept here |
| 38 | `PLAYER.C`, the step sounds, 3132 | `(lz & 4095) == 49152` is never true, so stepping on a thing never sounds like it | read |
| 39 | `ACTORS.C`, `SIDEBOLT1`, 2170 | Flips on `l`, which nothing here has set: it is whatever the thing before left in it | read |
| 40 | `SECTOR.C`, `cheatkeys`, 2585 | Next or last weapon with nothing loaded takes out the foot, and then takes the step, 1 or -1, for a weapon's number: "next" draws the empty pistol | shown: a wild player, E1L1 tick 1206; kept here |
| 41 | `SECTOR.C`, `cheatkeys`, the holoduke | With none left it still plays the sound, at `sprite[-1]` | shown: kept here, less the reading |
| 42 | `SOUNDS.C`, `xyzsound`, 429 | A sound that goes round is started with its distance where its loudness belongs, and only on the left: the further off, the louder, until the next look round puts it right | shown: `TAPE=1 worldcheck.py`, sample for sample; kept here |
| 43 | `SOUNDS.C`, `pan3dsound`, 625 | One of several like sounds that has gone out of hearing stops the last of them to begin, not itself | shown the same way; kept here |
| 44 | `SOUNDS.C`, `TestCallBack`, 672 | When one of several like sounds ends, the last to begin is forgotten, whichever it was, so what is left is heard from where another was | shown the same way; kept here |
| 45 | `PLAYER.C`, 2482, and `SECTOR.C`, 2858 | Stopping the scream counts it out once in the mixer and once again by hand | read |
| 49 | `GAME.C`, `displayrooms`, 2968 | The light of a shot fades by a quarter each time the picture is drawn, so how long it lasts depends on the machine | read; here it fades by the tick |
| 50 | `MENUES.C`, `probe`, 753 | On a page with nothing to choose, going up points to line -1, which is what escape gives: "Are you sure you want to quit?" takes the up key for no | shown: `menucheck.py`; kept here |
| 51 | `PLAYER.C`, `processinput`, wherever it says `sector[p->cursectnum]` | Walking through walls puts the player in no sector, -1, and it goes on to read the one before the first: whether feet leave prints out there is up to whatever is in that memory | shown: `CHEATS=clip@30 worldcheck.py`, by printing it; here nowhere takes no print |
| 52 | `GAME.C`, `EGS`, 3169 | Off the map it makes things in sector -1, and links them in ahead of the first of its lists. With the holoduke out there, E1L4 was seen to go round for ever in the engine's `getzrange` six ticks later, most likely for that | shown: `WILD=1 CHEATS=clip@6,stuff@8 worldcheck.py`, and a debugger; here nothing is made out there, so the two part when something would be |
| 53 | `GAME.C`, `displayrest`, 2317 | With the map let go of, it moves by a share of the player's push each time the picture is drawn, so how fast it goes depends on the machine | read; here it moves by the tick |
| 54 | `GAME.C`, `EGS`, 3214 | What a thing stands on is copied from its maker, and the hologram's is -1. Until it is full grown, whether it is drawn falling is up to whatever is in that memory | shown: `WILD=1 POSES=1 CHEATS=cornholio@4,stuff@8 worldcheck.py`, three looks in 456,313 over six players; here it is the floor |
| 55 | `ACTORS.C`, `movesprite`, 542 | Something that slips through a crack into no sector answers that it hit 16384 less 1, which is neither a wall, a ceiling nor a thing. A freezer's shot that would have bounced goes out instead | shown: `FULL=1 worldcheck.py` and a debugger; kept here |
| 56 | `SECTOR.C`, `checksectors`, 2913 | Walking out by a floor marked as the way out goes to the first level after any past the sixth, as though every episode had six. A switch that does the same thing knows that the others have eleven | read; put right here |
| 57 | `GAME.C`, `dobonus`, 9133, and `DUKE3D.H` | Time is meant to go by at 26 ticks a second, and `TICSPERFRAME` is 120 / 26, which as a whole number is 4: it goes at 30. The screen after a level still divides by 26, so a minute's play is shown as 1:09 | shown: `tallycheck.py`; kept here |
| 58 | `GAME.C`, `dobonus`, 9133 | The minutes are shown modulo 60: a level that took an hour and five minutes is said to have taken five | shown: `tallycheck.py`; kept here |
| 60 | `ACTORS.C`, `REACTOR`, 4292 | A reactor going up deletes the first other thing in its sector, four times over, without asking what it is. The player is one | read; kept here |
| 61 | `SECTOR.C`, `animatecamsprite`, 382 | A monitor gets a new picture, and is turned off when the player has gone, on every twelfth picture drawn, so how smooth it is depends on the machine | read; here it is every twelfth tick |
| 62 | `GAME.C`, `displayrooms`, 2915 | Only one mirror is drawn, the nearest, in sight or not. Any other shows what was last on the screen there | read; every one in sight is drawn here |
| 63 | `GAME.C`, `spawn`, 4808, against `se40code`, 2740 | Of the markers that show the room below, 42 is left off the list that is gone through, so it never does; it takes a 44 beside it | read; kept |
| 64 | `MENUES.C`, `menus`, 2310 | Typing a name for a saved game and then thinking better of it leaves what was typed in the list, over the name of the game that is still there | read; the name comes back here |
| 65 | `MENUES.C`, `menus`, 1368 | "Enter password" chosen for itself starts with whatever was last typed there, or for a saved game | read; here it starts with nothing |
| 66 | `MENUES.C`, `loadplayer`, 422 | Loading a game with the lock off puts back what every such wall showed from where it was kept, though a force field uses the same place for something else and is then given picture 0 | read; here only what the lock hid comes back |
| 67 | `MENUES.C`, `menus`, 2720, against `PREMAP.C`, 1378 | A map chosen from the list for several players is begun as level 7 of the first episode, and only level 8 is looked for by the name chosen, so it is not that map that is played | read; here it is |
| 68 | `PREMAP.C`, `resetpspritevars`, 1093 | Between levels everybody is made a copy of the first player before what each had is given back, and health is not among what is, so all start the next level with the first player's | shown: `PLAYERS=4 COOP=1 worldcheck.py`; kept here |
| 69 | `GAMEDEF.C`, `parse`, 2600 | Coming back to life among several sets where a body was a tick ago to its height and not its y: `bposy` is given `oposz`. It is drawn for one tick on its way from there | shown: the same; kept here |
| 70 | `SECTOR.C`, `checksectors`, 2973 | Opening something at a mirror ends there only if it is the player being looked at, and only if the mirror is not already sounding. Two machines playing together look at different players, so they part company | read; here it is so for everybody, and in the copy compared with |
| 71 | `SECTOR.C`, `animatecamsprite`'s owner, 394 | Whose camera a screen shows is asked of the player being looked at, on each machine for itself | read; that is only drawn, and is so here |
| 72 | `MENUES.C`, `menus`, 2724 | Choosing a map for several, whether what is killed comes back is asked of how hard the last game was and not the next, and as 3 where that is 4 at its hardest | read; here it is asked of the next |
| 73 | `GAME.C`, `typemode`, 2167 | "SEND MESSAGE TO..." asks if a key is past 1 *or* before the last, as every key is. Any other than those listed sends to all, and escape gives up only because it comes before 1 | read; kept here |
| 74 | `MENUES.C`, `menus`, 2828 | In the shareware USER MAP has nothing of its own to do and goes on to what START GAME does | read; kept here |
| 75 | `ACTORS.C`, `moveeffectors`, 5677 | The room that is a beast aims with the angle from the player to it, and not the other way about, so what it fires goes away from whoever it is after | shown: `MACHINES=5 worldcheck.py`; kept here |
| 76 | `SECTOR.C`, `operatesectors`, 967 | Pressing what falls a piece at a time, once its own piece has gone, reads the tag of the thing before the first | shown: `MACHINES=21`; here nothing else is told, and it still sounds |
| 77 | `SECTOR.C`, `operatesectors`, 632 | A split door whose corners are no longer square, as when a room that turns has a corner in common with it, has no middle to be found, and the wall before the first is read for one | shown: `MACHINES=5,126` with a turning room beside the door; here it does not part |
| 78 | `ACTORS.C`, `moveeffectors`, 6679 | An escalator pushes only the player at this machine, though it lifts them all | read; here it does both to everybody |

JFDuke, which the comparisons run, has some of its own. `MV_16BitReverb` in
`mix.c` was assembler, and its C takes the sign with the top byte, so an echo
reads the next table down for anything below zero. Its menus say "75%%" for
75%, and put the lone spinning sign eight across from where it was. They are
put right in the copy compared with, and there the side bolt (39) flips as the
upright one does, which is what is done here.

The demos the game came with (`DEMO=file worldcheck.py`) play the same here as
in the released source, every tick. In two of the three the player dies early
in both, so the released source is not quite the program they were made with.
