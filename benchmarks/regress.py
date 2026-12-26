#!/usr/bin/env python3
"""Has a change made the benchmarks slower? For use before it is pushed.

    python3 benchmarks/regress.py REV [--inputs DIR] [--runs N] [--flags F ...]
                                  [--build] [NAME ...]

Builds each program as REV had it, compiler and all, and as this tree has it,
and times them in turn on one core. It says which are over 3% slower or 10%
larger, having run those again to be sure, and exits 1 if any is. Inputs are
small, so nothing here is for `results.csv`: that is `record.py`'s.

DIR keeps what is slow to make: each REV's C, and the inputs. `fasta` has to be put
there, the game's generator, and `uuf.cnf`, any of SATLIB's. --build
stops before any clock starts, and may be run beside other work; the rest may not.
--flags are for this tree's build only, as `-DHEW_TASKS`.
"""
import argparse
import concurrent.futures
import hashlib
import os
import resource
import subprocess
import sys
import tempfile
import time

import record
from record import BENCH, HERE, answer, hewc, once

ROOT = os.path.dirname(HERE)
# Smaller than what is recorded, where that takes over a second or so.
LESS = {"fannkuch-redux": (["10", "3628800"], None),
        "k-nucleotide": ([], 5000000), "binary-trees": ([], b"18\n"),
        "heapsort": ([], b"2000000\n"), "lru": ([], b"1000 10000000\n")}
WHERE = {n: (b[0], b[1], *LESS.get(n, (b[2], b[3]))) for n, b in BENCH.items()}
WHERE["satlib"] = ("satlib/satlib.hew", "main", [], None)
TURBO = "/sys/devices/system/cpu/intel_pstate/no_turbo"
SLOWER, LARGER = 1.03, 1.10
C = """import sys; sys.path.insert(0, 'interpreter'); import hewc
hewc.build('benchmarks/' + sys.argv[1], sys.argv[2], sys.argv[3])"""


def tree(rev, tmp):
    """All of REV, as files."""
    at = os.path.join(tmp, "rev")
    os.mkdir(at)
    tar = subprocess.run(["git", "-C", ROOT, "archive", rev], check=True,
                         capture_output=True).stdout
    subprocess.run(["tar", "-x", "-C", at], input=tar, check=True)
    return at


def make(job):
    at, name, c, out, flags = job
    path, entry = WHERE[name][:2]
    if not os.path.exists(c):
        half = c[:-2] + ".half.c"
        r = subprocess.run([sys.executable, "-c", C, path, entry, half], cwd=at,
                           text=True, capture_output=True)
        if r.returncode:
            return f"{name}: {r.stderr[-400:]}"
        os.replace(half, c)
    links = [x for lib in hewc.LINK for x in hewc.LINK[lib]
             if hewc.library(lib) in open(c).read()]
    subprocess.run([*hewc.CC, *flags, c, "-o", out, *links], check=True)


def given(name, inputs):
    """The file a program reads, made if it is not there."""
    inp = WHERE[name][3]
    if name == "satlib":
        return os.path.join(inputs, "uuf.cnf")
    if inp is None:
        return None
    path = os.path.join(inputs, name + "." + hashlib.sha256(
        repr(inp).encode()).hexdigest()[:8])
    if not os.path.exists(path):
        half = path + ".half"
        if isinstance(inp, bytes):
            with open(half, "wb") as f:
                f.write(inp)
        elif isinstance(inp, tuple):
            subprocess.run([sys.executable, os.path.join(HERE, inp[0]), inputs,
                            inp[1]], check=True)
            os.replace(os.path.join(inputs, inp[1] + ".in"), half)
        else:
            with open(half, "wb") as f:
                subprocess.run([os.path.join(inputs, "fasta"), str(inp)],
                               stdout=f, check=True)
        os.replace(path + ".half", path)
    return path


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawTextHelpFormatter)
    p.add_argument("rev")
    p.add_argument("names", nargs="*", metavar="NAME")
    p.add_argument("--inputs", default=os.path.expanduser(
        "~/.cache/hew-bench/regress"))
    p.add_argument("--runs", type=int, default=3)
    p.add_argument("--flags", nargs="+", default=[])
    p.add_argument("--build", action="store_true")
    a = p.parse_args()
    os.makedirs(a.inputs, exist_ok=True)
    rev = record.git("rev-parse", "--short", a.rev)
    names = [n for n in a.names or WHERE if can(n, a.inputs)]
    with tempfile.TemporaryDirectory() as tmp:
        was = tree(rev, tmp)
        mine = hashlib.sha256()
        for d in ("interpreter", "benchmarks", "std", "core"):
            for at, _, fs in sorted(os.walk(os.path.join(ROOT, d))):
                for f in sorted(fs):
                    if f.endswith((".py", ".hew", ".c")):
                        mine.update(open(os.path.join(at, f), "rb").read())
        now = "tree-" + mine.hexdigest()[:10]
        jobs = [(at, n, os.path.join(a.inputs, f"{n}.{v}.c"),
                 os.path.join(tmp, f"{n}.{k}"), f)
                for k, at, v, f in (("was", was, rev, []),
                                    ("now", ROOT, now, a.flags.copy()))
                for n in names]
        with concurrent.futures.ThreadPoolExecutor(6) as pool:
            bad = [e for e in pool.map(make, jobs) if e]
        if bad:
            sys.exit("\n".join(bad))
        for n in names:
            given(n, a.inputs)
        if a.build:
            return 0
        if moving():
            print("The processor may change its clock, so a few in a hundred "
                  "mean nothing.\nTo fix it: echo 1 | sudo tee " + TURBO)
        worse = []
        for n in names:
            quiet()
            args, inp, best = WHERE[n][2], given(n, a.inputs), {}

            def turn(times):
                for _ in range(times):
                    for k in ("was", "now"):
                        out = os.path.join(tmp, "out." + k)
                        w, _, mb, status = once(
                            ["taskset", "-c", "4", os.path.join(tmp, f"{n}.{k}"),
                             *args], inp, out)
                        w0, mb0, _ = best.get(k, (w, mb, 0))
                        best[k] = min(w, w0), min(mb, mb0), \
                            (answer(n, out), status)
                (t, m, x), (u, l, y) = best["was"], best["now"]
                return u / t > SLOWER or l > m * LARGER + 1, x == y
            slow, same = turn(a.runs)
            if slow:
                slow, same = turn(2 * a.runs)
            (t, m, _), (u, l, _) = best["was"], best["now"]
            print(f"{n:20}{t:8.3f} s {u:8.3f} s {u / t - 1:+7.1%}"
                  + (f"{m:7} MB {l:5} MB" if max(m, l) > floor() else " " * 19)
                  + ("  WORSE" if slow else "")
                  + ("" if same else "  A DIFFERENT ANSWER"), flush=True)
            if slow or not same:
                worse.append(n)
        print(f"{len(worse)} of {len(names)} worse than {rev}")
        return 1 if worse else 0


def busy(seconds=2):
    """How many cores were at work, over a moment in which we did nothing."""
    def spent():
        with open("/proc/stat") as f:
            t = [int(x) for x in f.readline().split()[1:9]]
        return sum(t) - t[3] - t[4]
    a = spent()
    time.sleep(seconds)
    return (spent() - a) / os.sysconf("SC_CLK_TCK") / seconds


def floor():
    """A child starts as a copy of this process, so a peak no higher than ours
       says nothing about it."""
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024 + 1


def moving():
    try:
        with open(TURBO) as f:
            return f.read().strip() == "0"
    except OSError:
        return True


def quiet():
    """Wait for the machine to have nothing else to do, or give up."""
    for _ in range(15):
        if (cores := busy()) < 1:
            return
    sys.exit(f"{cores:.1f} cores are at other work, so no time taken now would "
             f"mean anything")


def can(name, inputs):
    """Whether there is what its input comes from, which is not kept here."""
    need = "uuf.cnf" if name == "satlib" else "fasta" \
        if isinstance(WHERE[name][3], int) else ""
    if os.path.exists(os.path.join(inputs, need)):
        return True
    print(f"{name}: skipped, no {need} in {inputs}")
    return False


if __name__ == "__main__":
    sys.exit(main())
