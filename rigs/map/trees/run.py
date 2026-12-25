#!/usr/bin/env python3
"""`ordered` against Rust's `BTreeMap` and C++'s `std::map`, a red-black tree.

    python3 rigs/map/trees/run.py [KEYS ...]

Puts in KEYS scattered `u32` keys, looks each up in another order, then takes
each out: ns a key for each, best of five. Needs rustc (or RUSTC) and g++.
"""
import os
import resource
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
HEWC = os.path.join(HERE, "..", "..", "..", "interpreter", "hewc.py")


def once(exe, given):
    with open(given, "rb") as i:
        t = time.perf_counter()
        p = subprocess.Popen([exe], stdin=i, stdout=subprocess.PIPE)
        said = p.stdout.read()
        _, status, use = os.wait4(p.pid, 0)
        t = time.perf_counter() - t
    assert status == 0, exe
    return t, use.ru_maxrss // 1024, said


def main():
    with tempfile.TemporaryDirectory() as d:
        exe = {n: os.path.join(d, n) for n in ("ordered", "BTreeMap", "std::map")}
        # Run apart: a child's peak starts at ours, so ours has to be small.
        subprocess.run([sys.executable, HEWC, os.path.join(HERE, "ordered.hew"),
                        "main", exe["ordered"]], check=True)
        subprocess.run([os.environ.get("RUSTC", "rustc"), "--edition", "2024",
                        "-C", "opt-level=3", "-C", "target-cpu=native",
                        os.path.join(HERE, "btreemap.rs"), "-o",
                        exe["BTreeMap"]], check=True)
        subprocess.run(["g++", "-O3", "-march=native",
                        os.path.join(HERE, "stdmap.cc"), "-o",
                        exe["std::map"]], check=True)
        given = os.path.join(d, "in")
        for n in map(int, sys.argv[1:] or (1000000, 3000000)):
            took, mb, said = {}, {}, set()
            for upto in range(3):
                with open(given, "w") as f:
                    f.write(f"{n} {upto}\n")
                for _ in range(5):
                    for name, x in exe.items():
                        t, mb[name], out = once(x, given)
                        took[name, upto] = min(took.get((name, upto), t), t)
                        if upto == 2:
                            said.add(out)
            assert len(said) == 1, "they disagree"
            print(f"{n} keys      insert look up remove    total    peak")
            ours = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
            for name in exe:
                peak = f"{mb[name]:4} MB" if mb[name] > ours else ""
                a, b, c = (took[name, i] for i in range(3))
                print(f"  {name:10}" + "".join(
                    f"{x / n * 1e9:8.0f}" for x in (a, b - a, c - b))
                    + f"{c:8.2f} s {peak}")


if __name__ == "__main__":
    main()
