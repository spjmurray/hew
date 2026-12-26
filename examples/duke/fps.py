"""How fast Duke draws, one build beside another.

    python3 examples/duke/fps.py GRP DUKE [DUKE ...] [--levels 1 2 3] [--runs N]

Plays each level of the shareware for a few seconds, walking forward, in a window
nobody sees, the builds in turn. The game's own time is what it takes to work out a
frame, on its thread. It is what a compiler can change, and the figure to go by, at
the 60 frames a second the game is played at. The same build twice differs by up to
6 in a hundred, so give one twice, by two names, before you believe a difference.

--rate 0 is as many frames as there can be. That is mostly the card, and where the
card changes its clock as it likes the same build gives 650 and then 2,600.
"""
import argparse
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "benchmarks"))
from regress import quiet                                        # noqa: E402

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("grp")
p.add_argument("dukes", nargs="+")
p.add_argument("--levels", nargs="+", default=["1", "2", "3", "4", "5", "6"])
p.add_argument("--runs", type=int, default=3)
p.add_argument("--secs", default="4")
p.add_argument("--rate", default="60")
a = p.parse_args()
with tempfile.TemporaryDirectory() as tmp:
    so = os.path.join(tmp, "fps.so")
    subprocess.run(["cc", "-O2", "-shared", "-fPIC", os.path.join(HERE, "fps.c"),
                    "-o", so, "-ldl", "-lSDL2"], check=True)
    env = {**os.environ, "SDL_VIDEODRIVER": "offscreen", "SDL_AUDIODRIVER": "dummy",
           "LD_PRELOAD": so, "SECS": a.secs, "RATE": a.rate, "SAVES": tmp}
    print("level  build                 fps  frame ms  slowest 1%  own ms  slowest 1%  MB")
    for level in a.levels:
        quiet()
        best = {}
        for _ in range(a.runs):
            for d in a.dukes:
                r = subprocess.run(
                    [sys.executable, "-B", os.path.join(HERE, "duke.py"),
                     os.path.abspath(d), a.grp, f"E1L{level}.MAP", "2"], env=env,
                    capture_output=True, text=True, errors="replace", timeout=60)
                said = [x for x in r.stderr.splitlines() if x.startswith("FRAMES")]
                if not said:
                    sys.exit(f"{d}, level {level}: {r.stderr[-500:]}")
                v = [float(x) for x in said[0].split()[1:]]
                best[d] = [min(x) for x in zip(best.get(d, v), v)]
        for d, (_, mid, slow, own, ownslow, mb) in best.items():
            print(f"E1L{level}   {os.path.basename(d):18}{1000 / mid:7.0f}{mid:10.2f}"
                  f"{slow:12.2f}{own:8.2f}{ownslow:12.2f}{mb:4.0f}", flush=True)
