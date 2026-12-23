#!/usr/bin/env python3
"""Time hew against published programs, and keep the figures.

    python3 benchmarks/record.py [--rivals DIR] [--runs N] [--note TEXT] [NAME ...]
    python3 benchmarks/record.py --show

Appends one row per program and implementation to `results.csv`, then
prints the newest figures. Nothing is recorded for an implementation whose
output is wrong. Figures are only comparable within one `batch`: a batch is
one machine, one sitting, with the runs interleaved.

Rivals are not in this repository. DIR holds them, built, under the names in
RIVALS; one that is missing is skipped. `README.md` says where each is from.
"""
import argparse
import csv
import datetime
import hashlib
import os
import platform
import resource
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "interpreter"))
import hewc                                                        # noqa: E402

OUT = os.path.join(HERE, "results.csv")
COLS = ["batch", "commit", "machine", "benchmark", "size", "implementation",
        "wall_s", "cpu_s", "peak_mb", "runs", "note"]

# name: (hew file, entry, hew arguments, FASTA size or None, size label)
BENCH = {
    "fannkuch-redux": ("fannkuch/fannkuch.hew", "fannkuch",
                       ["11", "39916800"], None, "11"),
    "reverse-complement": ("revcomp/revcomp.hew", "main", [], 25000000,
                           "25000000"),
    "k-nucleotide": ("knucleotide/knucleotide.hew", "main", [], 25000000,
                     "25000000"),
}
# name: [(label, file in DIR, arguments)]. INPUT is the FASTA file's path.
RIVALS = {
    "fannkuch-redux": [
        ("C, our transliteration", "fannkuch_c", ["11"]),
        ("C gcc #1, 2011", "fannkuchredux_1_gcc", ["11"])],
    "reverse-complement": [
        ("C gcc #1, 2011, threads", "revcomp_1_gcc", []),
        ("C gcc #2, 2011", "revcomp_2_gcc", []),
        ("C gcc #4, 2011", "revcomp_4_gcc", []),
        ("C++ g++ #3, 2011", "revcomp_3_gpp", []),
        ("C++ g++ #4, 2011, threads", "revcomp_4_gpp", [])],
    "k-nucleotide": [
        ("C, Zerfas", "kn_c", ["INPUT"]),
        ("C, Zerfas, threads", "kn_cmp", ["INPUT"]),
        ("Rust #8", "kn_rust", ["INPUT"]),
        ("Go #7, threads", "kn_go", ["INPUT"])],
}


def git(*a):
    return subprocess.run(["git", "-C", HERE, *a], text=True,
                          capture_output=True).stdout.strip()


def machine():
    cpu = platform.machine()
    try:
        with open("/proc/cpuinfo") as f:
            cpu = next(x.split(":")[1].strip() for x in f
                       if x.startswith("model name"))
    except (OSError, StopIteration):
        pass
    return f"{cpu}, {os.cpu_count()} cores"


def once(cmd, inp, out):
    with open(inp or os.devnull, "rb") as i, open(out, "wb") as o:
        t = time.perf_counter()
        p = subprocess.Popen(cmd, stdin=i, stdout=o, stderr=subprocess.DEVNULL)
        _, status, use = os.wait4(p.pid, 0)
        t = time.perf_counter() - t
    return t, use.ru_utime + use.ru_stime, use.ru_maxrss // 1024, status


def answer(name, path):
    """What the outputs must agree on. fannkuch's formats differ, so there
       it is the checksum and the maximum."""
    if name == "fannkuch-redux":
        text = open(path).read()
        nums = [int(x) for x in "".join(
            c if c.isdigit() else " " for c in text.split("Tally")[-1]).split()]
        return (nums[0] - nums[1], nums[2]) if "Tally" in text \
            else (nums[0], nums[-1])
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 20):
            h.update(b)
    return h.hexdigest()


def show(rows):
    for name in dict.fromkeys(r["benchmark"] for r in rows):
        mine = [r for r in rows if r["benchmark"] == name]
        last = [r for r in mine if r["batch"] == mine[-1]["batch"]]
        hew = next((float(r["wall_s"]) for r in last
                    if r["implementation"] == "hew"), None)
        print(f"\n{name}, size {last[0]['size']}, at {last[0]['commit']}")
        for r in sorted(last, key=lambda r: float(r["wall_s"])):
            rel = f"{float(r['wall_s']) / hew:5.2f}x" if hew else ""
            print(f"  {r['implementation']:28} {float(r['wall_s']):7.3f} s "
                  f"{rel}  cpu {float(r['cpu_s']):7.3f} s  "
                  + (f"{r['peak_mb']:>4} MB" if r["peak_mb"] != "" else ""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rivals", default="")
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--note", default="")
    ap.add_argument("--show", action="store_true")
    ap.add_argument("names", nargs="*")
    a = ap.parse_args()
    old = []
    if os.path.exists(OUT):
        with open(OUT, newline="") as f:
            old = list(csv.DictReader(f))
    if a.show:
        show(old)
        return 0
    stamp = datetime.datetime.now(datetime.timezone.utc)
    head = {"batch": stamp.strftime("%Y-%m-%dT%H:%MZ"),
            "commit": git("rev-parse", "--short", "HEAD")
            + ("+" if git("status", "--porcelain", "-uno") else ""),
            "machine": machine(), "runs": a.runs, "note": a.note}
    rows, bad = [], 0
    with tempfile.TemporaryDirectory() as tmp:
        fasta = os.path.join(a.rivals, "fasta_1_gcc")
        for name in a.names or BENCH:
            src, entry, args, letters, size = BENCH[name]
            exe, inp = os.path.join(tmp, "hew"), None
            if letters:
                if not os.path.exists(fasta):
                    print(f"{name}: needs {fasta or 'fasta_1_gcc'} for input")
                    bad += 1
                    continue
                inp = os.path.join(tmp, f"fasta{letters}")
                if not os.path.exists(inp):
                    with open(inp, "wb") as f:
                        subprocess.run([fasta, str(letters)], stdout=f,
                                       check=True)
            hewc.build(os.path.join(HERE, src), entry, exe)
            field = [("hew", [exe, *args])]
            for label, f, extra in RIVALS[name]:
                p = os.path.join(a.rivals, f)
                if a.rivals and os.path.exists(p):
                    field.append((label, [p, *(inp if x == "INPUT" else x
                                               for x in extra)]))
            got, best = {}, {}
            for i in range(a.runs):
                for label, cmd in field:
                    o = os.path.join(tmp, "out")
                    r = once(cmd, inp, o if i == 0 else os.devnull)
                    if i == 0:
                        got[label] = r[3] == 0 and answer(name, o)
                    best[label] = min(best.get(label, r), r)
            # Nobody is trusted to be right alone, hew least of all.
            votes = list(got.values())
            right = max(votes, key=votes.count)
            for label, (wall, cpu, mb, _) in best.items():
                if got[label] is False or got[label] != right:
                    print(f"{name}: {label} gave the wrong answer")
                    bad += 1
                    continue
                # A child starts as a copy of this process, so a peak no
                # higher than ours says nothing about it.
                if mb <= resource.getrusage(resource.RUSAGE_SELF).ru_maxrss \
                        // 1024:
                    mb = ""
                rows.append({**head, "benchmark": name, "size": size,
                             "implementation": label, "wall_s": f"{wall:.4f}",
                             "cpu_s": f"{cpu:.4f}", "peak_mb": mb})
    new = not old
    with open(OUT, "a", newline="") as f:
        w = csv.DictWriter(f, COLS)
        if new:
            w.writeheader()
        w.writerows(rows)
    show(old + rows)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
