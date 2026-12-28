#!/usr/bin/env python3
"""hew interpreter test suite.

Every example in examples/ has expected static errors and expected dynamic
behaviour. This is the regression baseline: anything that changes these
results is either a fix (update the expectation deliberately) or a bug.

    python3 tests/run_tests.py            run everything
    python3 tests/run_tests.py -v         show each case
    python3 tests/run_tests.py PART...    run those of tests/parts/ alone
    python3 tests/run_tests.py -j N       at most N parts at once (8)

The cases are in `tests/parts/`, what they share in `tests/common.py` and
`tests/programs.py`. Each part is a process of its own, the longest first;
those in `ALONE` come last, one at a time.

A new part is a file in `tests/parts/`, found by being there, and a row of
`TABLE`. It reports by `common.case`. For a file with a `check(case)`, as
`tests/floats.py` has, the part is what `parts/floats.py` is.
"""
import argparse
import ctypes
import json
import os
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PARTS = os.path.join(HERE, "parts")

# Each part: the seconds it takes, until this machine has its own figure, and
# the fewest cases it may report. A part that gains cases should say so here.
TABLE = {
    "duke_proved_1": (468, 21),
    "duke_refuted_1": (252, 20),
    "duke_proved_2": (237, 13),
    "duke_runs": (231, 65),
    "containers": (219, 19),
    "duke_proved_3": (200, 13),
    "hashed_map": (199, 20),
    "lrat": (186, 60),
    "duke_tapes": (164, 46),
    "vacid": (161, 47),
    "duke_refuted_3": (158, 20),
    "duke_proved_4": (158, 12),
    "duke_refuted_2": (154, 20),
    "programs": (135, 45),
    "ordered_map": (122, 12),
    "lowering": (94, 123),
    "proofs": (88, 33),
    "servers": (87, 118),
    "unsound": (84, 221),
    "prover": (80, 34),
    "compiled_maps": (57, 33),
    "duke_readers": (53, 38),
    "duke_std": (51, 14),
    "canvased": (100, 172),
    "elementary": (6, 6),
    "zipped": (192, 71),
    "vorbis": (6, 11),
    "compiled": (27, 31),
    "floats": (20, 39),
    "checker": (5, 163),
    "duke_wire": (4, 9),
    "modules": (4, 39),
    "ownership": (3, 45),
    "language": (1, 82),
    "deadlines": (1, 96),
    "maps": (1, 31),
}
# What a busy machine could make fail.
ALONE = {
    "deadlines": "how soon an interpreted program is stopped",
    "servers": "compiled servers that give up on a request or a database in "
               "milliseconds",
    "duke_wire": "a relay given 100 ms to pass on what it was told",
}


def outlive_nobody(runner):
    """Go on in a child, and take its whole group when the runner goes.

    A part is the leader of a group. What it starts would outlive it if the
    runner were killed, so the leader only waits, for either of the two.
    """
    either = {signal.SIGTERM, signal.SIGCHLD}
    signal.pthread_sigmask(signal.SIG_BLOCK, either)
    ctypes.CDLL(None).prctl(1, signal.SIGTERM)          # PR_SET_PDEATHSIG
    if os.getppid() != runner:
        sys.exit(1)
    child = os.fork()
    if not child:
        signal.pthread_sigmask(signal.SIG_UNBLOCK, either)
        ctypes.CDLL(None).prctl(1, signal.SIGKILL)
        return
    signal.signal(signal.SIGINT, signal.SIG_IGN)        # the child tidies up
    while True:
        if signal.sigwait(either) == signal.SIGTERM:
            os.killpg(0, signal.SIGKILL)
        done, status = os.waitpid(child, os.WNOHANG)
        if done:
            rc = os.waitstatus_to_exitcode(status)
            os._exit(rc if rc >= 0 else 128 - rc)


def clock(s):
    return f"{int(s) // 60}:{int(s) % 60:02}"


class Part:
    def __init__(self, name, last):
        seconds, self.least = TABLE.get(name, (60, 1))
        was = last.get(name, {})
        self.name, self.expect = name, was.get("time", seconds)
        self.cases = was.get("cases", self.least)
        self.alone = name in ALONE
        self.results, self.read, self.proc = [], 0, None
        self.fault = None

    def start(self, tmp, verbose):
        self.to = os.path.join(tmp, self.name + ".cases")
        self.log = os.path.join(tmp, self.name + ".log")
        open(self.to, "w").close()
        env = {**os.environ, "HEW_SUITE_RESULTS": self.to,
               "PYTHONUNBUFFERED": "1",
               # Some cases copy a directory that others import from.
               "PYTHONPYCACHEPREFIX": os.path.join(tmp, "pycache")}
        with open(self.log, "w") as out:
            self.proc = subprocess.Popen(
                [sys.executable, os.path.abspath(__file__), "--part", self.name,
                 str(os.getpid())]
                + ["-v"] * verbose, stdin=subprocess.DEVNULL, stdout=out,
                stderr=subprocess.STDOUT, env=env, start_new_session=True)
        self.began = time.monotonic()

    def poll(self):
        """Take in the cases it has reported, and say whether it has ended."""
        ended = self.proc.poll() is not None
        with open(self.to, "rb") as f:
            f.seek(self.read)
            new = f.read()
        new = new[:new.rfind(b"\n") + 1]
        self.read += len(new)
        self.results += [json.loads(x) for x in new.splitlines()]
        return ended

    def signal(self, how):
        try:
            os.killpg(self.proc.pid, how)
        except (ProcessLookupError, PermissionError):
            pass

    def wrong(self):
        """What is wrong with the part itself, whatever its cases say."""
        rc, n = self.proc.returncode, len(self.results)
        if rc:
            with open(self.log, errors="replace") as f:
                tail = f.read().rstrip().split("\n")[-30:]
            return (f"part {self.name} died (status {rc}) after {n} cases",
                    "\n        ".join(tail))
        if not n:
            return f"part {self.name} reported no cases", ""
        if n < self.least:
            return (f"part {self.name} reported {n} cases, and at least "
                    f"{self.least} are recorded", "")
        return None


class Progress:
    def __init__(self):
        self.tty = sys.stderr.isatty()
        self.began = self.said = time.monotonic()

    def clear(self):
        if self.tty:
            sys.stderr.write("\r\x1b[K")
            sys.stderr.flush()

    def show(self, parts, running, waiting, jobs):
        now = time.monotonic()
        if not self.tty and now - self.said < 25:
            return
        self.said = now
        done = sum(len(p.results) for p in parts)
        total = sum(max(len(p.results), p.cases) if p.proc is None
                    or p.proc.returncode is None else len(p.results)
                    for p in parts)
        # As the runner would place what remains, if each took what it did.
        rest = [p.expect for p in waiting if p.alone]
        ends = []
        for p in running:
            left = max(p.expect - (now - p.began), 1)
            (rest if p.alone else ends).append(left)
        for p in waiting:
            if not p.alone:
                if len(ends) < jobs:
                    ends.append(p.expect)
                else:
                    ends[ends.index(min(ends))] += p.expect
        left = max(ends, default=0) + sum(rest)
        said = (f"{done}/{total} cases, {clock(now - self.began)} gone, "
                f"about {clock(left)} left")
        if self.tty:
            full = int(30 * done / max(total, 1))
            line = f"[{'#' * full}{'.' * (30 - full)}] {said}"
            width = shutil.get_terminal_size().columns - 1
            sys.stderr.write("\r\x1b[K" + line[:width])
        else:
            names = " ".join(p.name for p in running)
            sys.stderr.write(f"suite: {said}; running {names}\n")
        sys.stderr.flush()


def report(part, verbose):
    if verbose:
        print(f"── {part.name}")
        with open(part.log, errors="replace") as f:
            sys.stdout.write(f.read())
    else:
        for label, ok, detail in part.results:
            if not ok:
                print(f"  FAIL  {label}"
                      + (f"\n        {detail}" if detail else ""))
    if part.fault:
        print(f"  FAIL  {part.fault[0]}"
              + (f"\n        {part.fault[1]}" if part.fault[1] else ""))
    sys.stdout.flush()


def run(parts, jobs, verbose, tmp):
    waiting = sorted(parts, key=lambda p: (p.alone, -p.expect))
    running, progress = [], Progress()
    try:
        while waiting or running:
            while waiting and len(running) < jobs and (
                    not running or not (waiting[0].alone or running[0].alone)):
                running.append(waiting.pop(0))
                running[-1].start(tmp, verbose)
            for p in list(running):
                if p.poll():
                    running.remove(p)
                    p.signal(signal.SIGKILL)    # anything it left behind
                    p.took = time.monotonic() - p.began
                    p.fault = p.wrong()         # while its log is there
                    progress.clear()
                    report(p, verbose)
            progress.show(parts, running, waiting, jobs)
            time.sleep(0.2)
    finally:
        progress.clear()
        for p in running:
            p.signal(signal.SIGINT)         # so that it removes what it made
        until = time.monotonic() + 3
        while time.monotonic() < until and any(
                p.proc.poll() is None for p in running):
            time.sleep(0.1)
        for p in running:
            p.signal(signal.SIGKILL)
            p.proc.wait()


def main():
    ap = argparse.ArgumentParser(description="The hew test suite.")
    ap.add_argument("-v", action="store_true", help="show each case")
    ap.add_argument("-j", type=int, default=8, help="parts at once")
    ap.add_argument("part", nargs="*", help="of tests/parts/; all if none")
    a = ap.parse_args()
    here = sorted(f[:-3] for f in os.listdir(PARTS) if f.endswith(".py"))
    for name in a.part:
        if name not in here:
            ap.error(f"no part {name!r}; there are {' '.join(here)}")
    if a.j < 1:
        ap.error("-j must be at least 1")
    cache = os.path.join(os.environ.get("XDG_CACHE_HOME")
                         or os.path.expanduser("~/.cache"),
                         "hew", "suite-times.json")
    try:
        with open(cache) as f:
            last = json.load(f)
    except (OSError, ValueError):
        last = {}
    parts = [Part(n, last) for n in dict.fromkeys(a.part or here)]
    missing = [] if a.part else sorted(set(TABLE) - set(here))
    for name in missing:
        print(f"  FAIL  part {name} is recorded and is not there")

    signal.signal(signal.SIGTERM, signal.default_int_handler)
    began = time.monotonic()
    try:
        with tempfile.TemporaryDirectory() as tmp:
            run(parts, a.j, a.v, tmp)
    except KeyboardInterrupt:
        print("\ninterrupted", file=sys.stderr)
        return 130

    for p in parts:
        if not p.proc.returncode and p.results:
            last[p.name] = {"time": round(p.took, 1), "cases": len(p.results)}
    try:
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        with open(cache + ".new", "w") as f:
            json.dump(last, f, indent=1)
        os.replace(cache + ".new", cache)
    except OSError as e:
        print(f"the times were not kept: {e}", file=sys.stderr)

    broken = len(missing) + sum(p.fault is not None for p in parts)
    total = sum(len(p.results) for p in parts) + broken
    passed = sum(ok for p in parts for _, ok, _ in p.results)
    print(f"took {clock(time.monotonic() - began)}", file=sys.stderr)
    print(f"\n{passed}/{total} passed")
    return 0 if passed == total else 1


if __name__ == "__main__":
    if sys.argv[1:2] == ["--part"]:
        name, runner = sys.argv[2], int(sys.argv[3])
        del sys.argv[1:4]
        outlive_nobody(runner)
        runpy.run_path(os.path.join(PARTS, name + ".py"), run_name="__main__")
    else:
        sys.exit(main())
