#!/usr/bin/env python3
"""Race our own benchmarks against themselves on `map` and `ordered`.

    python3 rigs/map/run.py [--runs N] [NAME ...]

These are compiled WITHOUT being proved, which hewc.py will not do: see
hashed.hew.in and ordered.hew.in for what is and is not. So nothing goes in
results.csv. Every version must print what the benchmark prints. Problems for
the solver and the checker are random, of the shape of SATLIB's uf250, from a
fixed seed; SATLIB itself is not here.
"""
import argparse
import hashlib
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path[:0] = [HERE, os.path.join(ROOT, "interpreter")]
sys.setrecursionlimit(20000)
import hewc                                                        # noqa: E402
import versions as V                                               # noqa: E402

B = os.path.join(ROOT, "benchmarks")


def build(files, out):
    """`files` is a path in benchmarks/, or {name: text}."""
    if isinstance(files, str):
        path = os.path.join(B, files)
    else:
        d = out + ".src"
        os.makedirs(d, exist_ok=True)
        for n, s in files.items():
            with open(os.path.join(d, n), "w") as f:
                f.write(s)
        path = os.path.join(d, "main.hew")
    decls, checker = hewc.program(path)
    if checker.errors:
        raise SystemExit("\n".join(map(str, checker.errors)))
    with open(out + ".c", "w") as f:
        f.write(hewc.emit(decls, checker, path, "main"))
    subprocess.run([*hewc.CC, "-w", out + ".c", "-o", out], check=True)
    return out


def fasta(n):
    """The third sequence of the game's fasta. k-nucleotide reads no other."""
    seq, x = [], 42
    while True:
        x = (x * 3877 + 29573) % 139968
        seq.append(x)
        if x == 42:
            break
    p, c, cuts = [.3029549426680, .1979883004921, .1975473066391, 1], 0, []
    for q in p:
        c += q
        cuts.append(c)
    one = bytes(next(b for b, q in zip(b"acgt", cuts) if x / 139968 < q)
                for x in seq)
    at = 3 * n % len(one)
    s = (one[at:] + one * (5 * n // len(one) + 1))[:5 * n]
    return (b">THREE Homo sapiens frequency\n"
            + b"\n".join(s[i:i + 60] for i in range(0, len(s), 60)) + b"\n")


def cnf(nvars, clauses, seed):
    r = random.Random(seed)
    rows = [f"p cnf {nvars} {clauses}"]
    for _ in range(clauses):
        rows.append(" ".join(str(v if r.random() < .5 else -v)
                             for v in r.sample(range(1, nvars + 1), 3)) + " 0")
    return ("\n".join(rows) + "\n").encode()


def proofs(tmp, n):
    """Problems with no answer and a proof of each, as the checker reads them."""
    solver, out, seed = build("satlib/checked.hew", os.path.join(tmp, "chk")), [], 0
    while len(out) < n:
        seed += 1
        text = cnf(250, 1125, seed)
        said = subprocess.run([solver], input=text, capture_output=True).stdout
        head, _, proof = said.partition(b"\n")
        if head == b"s UNSATISFIABLE":
            out.append(str(len(text)).encode() + b"\n" + text + proof)
    return out


# A program starts with the peak memory of whatever started it, so something
# small does, and not Python.
LAUNCH = r"""
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int n, char **v) {
    int st; struct rusage u; pid_t p = fork();
    if (!p) { execv(v[2], v + 2); _exit(127); }
    wait4(p, &st, 0, &u);
    FILE *f = fopen(v[1], "w");
    fprintf(f, "%ld %d\n", u.ru_maxrss, st); fclose(f);
    return 0;
}
"""


RACES = {
    "k-nucleotide": ("25000000", lambda t: [fasta(25000000)], [
        ("its own table", "knucleotide/knucleotide.hew"),
        ("map", V.knucleotide)]),
    "lru": ("1000 3000000", lambda t: [b"1000 3000000\n"], [
        ("its own table and list", "lru/lru.hew"),
        ("map, own list", lambda: V.lru(False)),
        ("map and ordered", lambda: V.lru(True))]),
    "lru-large": ("1000000 3000000", lambda t: [b"1000000 3000000\n"], [
        ("its own table and list", "lru/lru.hew"),
        ("map, own list", lambda: V.lru(False)),
        ("map and ordered", lambda: V.lru(True))]),
    "heapsort": ("4000000", lambda t: [b"4000000\n"], [
        ("its own heap", "vacid/heapsort.hew"),
        ("ordered", V.heapsort)]),
    "lrat": ("20 proofs, 250 variables", lambda t: proofs(t, 20), [
        ("its own list", "lrat/lrat.hew"),
        ("map", V.lrat)]),
    "sat": ("4 problems, 250 variables",
            lambda t: [cnf(250, 1065, s) for s in range(4)], [
        ("a scan", lambda: V.satlib(False)),
        ("ordered", lambda: V.satlib(True))]),
    "sat-wide": ("10 problems, 16000 variables",
                 lambda t: [cnf(16000, 48000, s) for s in range(10)], [
        ("a scan", lambda: V.satlib(False)),
        ("ordered", lambda: V.satlib(True))]),
    "sparse": ("1000000 slots, 10000000 uses",
               lambda t: [b"1000000 10000000\n"], [
        ("its own arrays", lambda: V.sparse(False)),
        ("map", lambda: V.sparse(True))]),
    "sparse-empty": ("50000000 slots, 1000000 uses",
                     lambda t: [b"50000000 1000000\n"], [
        ("its own arrays", lambda: V.sparse(False)),
        ("map", lambda: V.sparse(True))]),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("name", nargs="*")
    a = ap.parse_args()
    bad = False
    with tempfile.TemporaryDirectory() as tmp:
        launch = os.path.join(tmp, "launch")
        subprocess.run(["cc", "-x", "c", "-", "-o", launch], input=LAUNCH,
                       text=True, check=True)
        for name in a.name or RACES:
            size, inputs, entries = RACES[name]
            files = []
            for i, x in enumerate(inputs(tmp)):
                files.append(os.path.join(tmp, f"{name}.{i}.in"))
                with open(files[-1], "wb") as f:
                    f.write(x)
            exes = [build(v if isinstance(v, str) else v(),
                          os.path.join(tmp, f"{name}.{i}"))
                    for i, (_, v) in enumerate(entries)]
            best, peak = [9e9] * len(exes), [0] * len(exes)
            said = [set() for _ in exes]
            for _ in range(a.runs):
                for i, exe in enumerate(exes):
                    total, all_said = 0, hashlib.sha256()
                    for p in files:
                        with open(p, "rb") as f, open(exe + ".out", "wb") as o:
                            t = time.perf_counter()
                            subprocess.run([launch, exe + ".use", exe],
                                           stdin=f, stdout=o, check=True)
                            total += time.perf_counter() - t
                        with open(exe + ".use") as u:
                            kb, status = map(int, u.read().split())
                        peak[i] = max(peak[i], kb // 1024)
                        with open(exe + ".out", "rb") as o:
                            all_said.update(b"%d " % status + o.read())
                    best[i] = min(best[i], total)
                    said[i].add(all_said.hexdigest())
            print(f"{name}, {size}")
            for i, (label, _) in enumerate(entries):
                same = said[i] == said[0] and len(said[i]) == 1
                bad |= not same
                print(f"    {label:24} {best[i]:8.3f} s  {best[i]/best[0]:5.2f}"
                      f"  {peak[i]:6} MB{'' if same else '   WRONG ANSWER'}",
                      flush=True)
    return bad


if __name__ == "__main__":
    sys.exit(main())
