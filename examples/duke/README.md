# Duke Nukem 3D, in hew

The shareware episode, all six levels, the full game's two more, and the
Atomic Edition's fourth, if you have them: read, drawn, heard and played by programs that are proved before
they are compiled. It never touches a float
until the graphics card does, and it cannot be made to read outside a file by
any file.

No game data is here. You need the shareware's `DUKE3D.GRP`.

This directory is not Apache 2.0, as the rest of hew is. The engine is Ken
Silverman's and the game 3D Realms', and their terms apply:
[`LICENCE.md`](LICENCE.md).

## Playing it

```sh
python3 interpreter/hewc.py examples/duke/duke.hew main duke     # some minutes: it proves it first
python3 examples/duke/duke.py ./duke DUKE3D.GRP                       # the title, and the menus
python3 examples/duke/duke.py ./duke DUKE3D.GRP E1L1.MAP [SKILL]      # straight in
python3 examples/duke/duke.py ./duke DUKE3D.GRP mine/MINE.MAP          # the same, a map of your own
```

It wants SDL2 and OpenGL 4.5. `FONT` names the SoundFont the music is played
on, and without one there is none. W, A, S and D walk, the mouse looks and
shoots, E opens, space jumps, the number keys choose a weapon, escape brings up the menu.
Tab puts the map over the picture, then in its place, then away; - and = are
further and nearer, and F lets go of the player to look about. Without the map
they make the picture smaller and bigger. F7 looks over the
player's shoulder. F2 saves and F3 loads; F6 saves where the last was, and F9
goes back to it. Saved games are `HEW0.SAV` to `HEW9.SAV` beside the `GRP`, or in
the folder `SAVES` names; the original's are left alone, and cannot be read.
P stops everything. F1 is help, F4 the sounds, F5 says what is playing and shift
F5 changes it, F8 is whether to be told things, F10 quits, F11 is brighter, and
F12 keeps a picture of the screen, as `DUKE0000.PCX` and up. I is the mark in the
middle, U whether the mouse looks up and down, and caps lock whether to run.
What is set is kept in `HEW.CFG`, in the same place. So is a recording, as
`DEMO1.DMO`: choose it in the options before a game is begun, and it ends with the
level, the player or the game; or of several players, with the level, the game or
whoever leaves it. The first there was is kept, as `DEMO1.OLD`. The
original can play it. The mark, and the mouse looking, start on, which the
original's do not.
`does` in `duke.hew` has the rest. The recordings the game came with play behind
the menus if they are beside the `GRP`, or in it. They were made with
an earlier version than the source that was released, which goes astray in two of
them, as this does on the same tick: the player dies, after 659 of 2164 ticks in
the first. There the source plays on over the body, and this goes on to the next.

Maps of your own are in the menu, with the episodes, if they are beside the `GRP`
or in the folder `MAPS` names. That wants the full game, as the original does.
K looks through whoever is in a recording. Where a map has cameras for the
purpose, one is seen from those as the player passes, as the original's are; while
one is made they show as a mark that blinks. The later edition's say which map they were made on, and it is found
by its name.

The cheats are typed while playing: D, N, then `cornholio` or `kroz` (not to be
hurt), `stuff` (everything), `weapons`, `inventory`, `items`, `keys`, `hyper`,
`clip` (walls are no matter), `cashman` (E throws money), `scotty11` to
`scotty16` (a level, or `scotty101` to `scotty311` in the full game), `unlock`
(every door, there too), `skill1` to `skill5`, `monsters` (gone, then back, then
left alone), `showmap`, `view` (over the shoulder), `coords`, `rate`, `debug`,
`todd`, `allen`, `beta` or `time`. `debug` counts what is drawn, since what the
original lists there, its cache, this has not got.
`weapons` gives what the game being played has: the devastator, laser trip
bombs, the freezer and the expander are there when the `GRP` is the full
game's, which is told by its having a second episode. The Atomic Edition is told
by its scripts, which have four more settings: how hard things fall, how much the
expander holds, how much litter is left lying, and what a trip bomb's beam looks
like. With it the shrinker's key goes to and fro between that and the expander. D steps to the right here as
well, so N has to be the very next key, and the player stands still until the
word is done with. At the hardest skill there are none.

### With others

`PLAYERS=4 python3 examples/duke/duke.py ./duke DUKE3D.GRP E1L1.MAP` has that
many, up to 8, and the machine plays all but the first, as the original's could.
It is each for himself; with `COOP=1` it is all on one side, and with `COOP=2`
each for himself with nothing coming back once taken. `FFIRE=1` lets friends be
hurt. K looks through the eyes of somebody on the same side, and O shows what the
others are holding. Nothing stops for the menus, though pause stops it for
all.
Without a map to begin with, the menu sets up the game. `NAME=` is what you are
called.

T is for saying something, to all or to one of them. Shift and F1 to F10 say
what `menu.txt` has for them, and alt and those shout what is in `DUKE.RTS`, if
that is beside the `GRP`.

After the last level of an episode they begin it again.

For people at machines of their own, one says how many and the others join:

    python3 examples/duke/duke.py ./duke DUKE3D.GRP --host 3 --name DUKE
    python3 examples/duke/duke.py ./duke DUKE3D.GRP --join 192.168.0.7 --name BALLS

Then any of them can begin a game from the menu; or the host says which map, as
above, and they are in it. Its maps are everybody's. All need the same `GRP`, and
port 23513 open at the host. Anybody can go and the rest play on, unless it is the
host. Saving saves it on every machine, and loading wants the same on all. There
are no cheats.

Each machine works out the whole game, and what goes between them is what each
player does in every tick, so a tick waits for the slowest. Meanwhile you see where
you will be, as in the original, and everybody else where they were.
`wire` says what is sent and believes nothing it is sent; `relay.py` carries it, in
the clear, and asks nobody who they are.

## Where things are

| | |
|---|---|
| `ints` `grp` `map` `art` `palette` `atlas` | what is in the archive; `report` prints all of it |
| `con` | the game's rules, compiled from its own scripts |
| `sight` `scene` `props` `pose` `window` | what can be seen, as triangles |
| `cut` | a room's outline in triangles, so that its floor is drawn once |
| `mirror` | what is in a mirror |
| `stack` | rooms one over the other |
| `hud` `dash` `pane` `overlay` `glass` | what is over the picture, and how big that is |
| `coarse` | the picture with half the detail |
| `chart` `ink` | the map: its lines, its floors, and small letters |
| `fixtures` | what only the full game has standing about: reactors, force spheres, the range |
| `works` | what only its maps have moving: lifts in two places, shields, escalators, drills; and a recording's cameras |
| `shoulder` | the view from behind the player |
| `space` `clip` `scan` `seen` `player` | where things are, moving, and lines of sight |
| `world` `things` `level` `tick` | a level, and one thirtieth of a second of it |
| `you` `keys` `gear` | the player |
| `stand` `slime` `fly` `machine` `effects` `act` `spawn` `hurt` `harm` `fire` `stir` | everything else in it |
| `ears` `mixer` | which sounds are heard, and the noise they make |
| `thrift` | which of a font's samples the songs will sound, so that the rest are not kept |
| `midi` `font` `voice` `song` `strip` `room` `echo` `dsp` `band` | the music |
| `front` `menu`, `menu.txt` | the title, the menus, and what they say |
| `options` `settled` `dials` | what can be set, as it is kept, and the keys that set it |
| `lock` | what is not for children |
| `pcx` | a picture of the screen |
| `save` `keep` | a saved game: what it is called and how it looked, and all the rest of it. `keep.py` writes `keep.hew`, from the types |
| `tally` | between levels: how it was done, and the end of the first episode |
| `monitor` | what a security camera sees, on the monitor |
| `film` `cinema` | the full game's films: unwinding one, and showing it |
| `words` `cheat` | the cheats: knowing one when it is typed, and what it does |
| `board` | maps of somebody's own |
| `club` `bots` `contest` | who is playing, those nobody is playing, and what sort of game it is |
| `wire`, `relay.py` | several machines, and what goes between them |
| `talk` `shouts` `totals` | what they say, what they shout, and who killed whom |
| `tape` `reel` | the recordings that play behind them, and making one |
| `load` `amp` `duke` | putting it together |

What is trusted is `std/io`, `std/screen` and `std/sound`, and the shaders in
`duke.glsl`, which can draw the wrong thing but not read the wrong place.

## Whether it is right

Not by eye or ear. Each part is laid beside the original's own code, unit by
unit, by a script that says what it compares:

| | |
|---|---|
| `ref.py` | every file, tile, sector, wall and sprite, by a second reader |
| `concheck.py` | the rules, against the original's compiler |
| `movecheck.py` `walkcheck.py` | single moves, and walks |
| `worldcheck.py` | whole levels a tick at a time: every sector, wall and thing; and with `BACK=1` that a recording plays back as it was |
| `HUDS=1`, `POSES=1`, `SOUNDS=1`, `TAPE=1 worldcheck.py` | what is over the picture, how things look, what is asked to sound, and every sample that comes out |
| `EYES=0`, `EYES=1`, `EYES=4`, `MAP=1 worldcheck.py` | where it is seen from, from over the shoulder, and in a recording; every line of the map |
| `MACHINES=5,16,17,18,19,21,22,26,35,126 worldcheck.py` | the same, in maps made up of rooms that move as only the full game's do |
| `MIRROR=1` with `POSES=1` | how things look in one |
| `OVER=1`, `UP=1`, `UP=2` with `HUDS=1` or `POSES=1` | the same as those, from over the shoulder or with the map up |
| `CHEATS=clip@50,stuff@90 worldcheck.py` | the same, with words typed before those ticks |
| `MONSTERS=BOSS1,BOSS3 worldcheck.py` | the same, with those, or `REACTOR`, `DUCK` and the like, in place of the monsters that are there |
| `ARMS=1 worldcheck.py` | the same, forever changing between the shrinker and what is either side of it |
| `LOCK=1 worldcheck.py` | the same, with the parental lock on and no shadows |
| `KEEP=1 worldcheck.py` | the same, saved and loaded every seventh tick |
| `PLAYERS=4`, with `COOP=1`, `FFIRE=1`, `ARMED=1` or `BOTS=1` | the same, for that many: on one side, hurting friends, with everything, or playing by themselves |
| `FULL=1`, `SEED=3 worldcheck.py` | the same, as if it were the full game; and another player |
| `menucheck.py` | the title, and thousands of presses in the menus: every picture, page and sound. `FULL=1` and `ATOMIC=1` for the other editions, and `MANY=1` with somebody to play against |
| `netcheck.py`, with `PLAYERS`, `SAY=1`, `GONE=500` | several copies of the game over a network, played wildly: that each has the same world at every tick |
| `tallycheck.py` | what is up between levels, against the released `dobonus` itself |
| `filmcheck.py` | films, every picture, when it is due and what is heard with it, against the released `ANIMLIB.C` and `playanm` |
| `fps.py` | how long it takes to work out a frame, one build beside another; not against the original |
| `framecheck.py`, and with `PLAN=1` or `LEAN=512` | the picture, the floors of the map, and the picture on its side, pixel by pixel |
| `synthcheck.py` `songcheck.py` `dspcheck.py` `stripcheck.py` | the music, against FluidSynth and floating point |

`worldcheck.py` wants the original: its released source, built without a
screen, to play what it is sent and say what became of it. The suite has what
needs neither that nor the game.

Where the original is wrong this is wrong in the same way, unless `BUGS.md`
says otherwise. That is also the count of what was found, there and in hew.

## What is not here

- A shot that goes clean off the map is stopped at 131072 either way, which is
  as far as a map can go. The original's flies on. Two runs in 120 with several
  players showed it.
- With the Atomic Edition's own `GRP`, forty of its forty-one maps do what the
  original's do tick by tick for as long as was tried, which was up to 500 ticks
  of each, and so does every weapon. E4L1 is played and drawn, but the original
  as it is built here for comparing never got through it, so nothing says
  whether the two agree. The full game's `GRP`, from before that edition, has
  not been tried.
- The tongue, which nothing in the game puts out.

## Things that cost time

- One call that writes the world makes the prover forget the world. Bind what
  you need first, and keep functions that both read and write it short.
- A proof that comes back UNKNOWN wants the function split, every time.
- The original's numbers are 16 bits wide where they are kept and 32 where
  they are worked out, and it depends on both. `small.hew` is those.
- Order is part of the rules: one more random number drawn, or two things
  taken in the other order, and everything after is different.
- `interpreter/hewprove.py` on the one module that changed takes seconds.
  Compiling the game proves everything and takes minutes.
