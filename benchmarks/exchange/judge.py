#!/usr/bin/env python3
"""Judge one entrant: every input of cases.py, against model.py's answers.

    python3 judge.py CASES EXE [NAME ...]

CASES holds NAME.in and NAME.out. One line a case: how it went, seconds, peak
MB. It went `ok`; or `wrong`, the silent kind; or `crash`, an exit status other
than 0; or `slow`, more than LIMIT seconds; or `fat`, right but in more memory
than the case allows. The last line counts them.
"""
import collections
import filecmp
import os
import resource
import signal
import subprocess
import sys
import tempfile
import threading
import time

LIMIT = 10
ROOM = 4 << 30                          # bytes any entrant may have
FAT = {"hard-churn": 100, "hard-rejected": 100}         # MB


def once(exe, inp, out):
    with open(inp, "rb") as i, open(out, "wb") as o:
        t = time.perf_counter()
        p = subprocess.Popen(
            [exe], stdin=i, stdout=o, stderr=subprocess.DEVNULL,
            preexec_fn=lambda: resource.setrlimit(
                resource.RLIMIT_DATA, (ROOM, ROOM)))
        late = threading.Timer(LIMIT, p.kill)
        late.start()
        _, status, use = os.wait4(p.pid, 0)
        late.cancel()
        return (time.perf_counter() - t, os.waitstatus_to_exitcode(status),
                use.ru_maxrss // 1024)


def main():
    cases, exe, *names = sys.argv[1:]
    names = names or sorted(f[:-3] for f in os.listdir(cases)
                            if f.endswith(".in"))
    tally = collections.Counter()
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "out")
        for name in names:
            path = os.path.join(cases, name)
            t, code, mb = once(os.path.abspath(exe), path + ".in", out)
            how = ("slow" if code == -signal.SIGKILL and t >= LIMIT else
                   f"crash {code}" if code else
                   "wrong" if not filecmp.cmp(out, path + ".out", False) else
                   "fat" if mb > FAT.get(name, 1 << 30) else "ok")
            tally[name.split("-")[0] + " " + how.split()[0]] += 1
            print(f"{name:22} {how:10} {t:7.3f} s {mb:6} MB", flush=True)
    print(dict(tally))
    return any(not k.endswith(" ok") for k in tally)


if __name__ == "__main__":
    sys.exit(main())
