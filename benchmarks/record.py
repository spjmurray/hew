#!/usr/bin/env python3
"""Time hew against published programs, and keep the figures.

    python3 benchmarks/record.py [--rivals DIR] [--satlib DIR] [--runs N]
                                 [--proofs DIR] [--note TEXT] [NAME ...]
    python3 benchmarks/record.py --show

Appends one row per program and implementation to `results.csv`, then
prints the newest figures. Nothing is recorded for an implementation whose
output is wrong. A rival does not change, so once it is timed only hew need be
again: what is shown is hew's newest row and the best of each rival's, from the
same machine and with the same note. Without a fixed clock, which the note should say,
figures are only comparable within one `batch`, which is one sitting.

Rivals are not in this repository. DIR holds them, built, under the names in
RIVALS; one that is missing is skipped. `README.md` says where each is from.
"""
import argparse
import csv
import datetime
import hashlib
import os
import platform
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "interpreter"))
import hewc                                                        # noqa: E402

OUT = os.path.join(HERE, "results.csv")
COLS = ["batch", "commit", "machine", "benchmark", "size", "implementation",
        "wall_s", "cpu_s", "peak_mb", "runs", "note"]

# name: (hew file, entry, hew arguments, standard input, size label), where
# the input is a FASTA size, the bytes themselves, None, or a program of cases
# and which of them, run apart so that our own peak stays below theirs
BENCH = {
    "fannkuch-redux": ("fannkuch/fannkuch.hew", "fannkuch",
                       ["11", "39916800"], None, "11"),
    "reverse-complement": ("revcomp/revcomp.hew", "main", [], 25000000,
                           "25000000"),
    "k-nucleotide": ("knucleotide/knucleotide.hew", "main", [], 25000000,
                     "25000000"),
    "pidigits": ("pidigits/pidigits.hew", "main", [], b"10000\n", "10000"),
    "binary-trees": ("binarytrees/binarytrees.hew", "main", [], b"21\n", "21"),
    "heapsort": ("vacid/heapsort.hew", "main", [], b"4000000\n", "4000000"),
    "lru": ("lru/lru.hew", "main", [], b"1000 3000000\n", "1000 3000000"),
    "exchange": ("exchange/entries/hew-2/engine.hew", "main", [],
                 ("exchange/cases.py", "day"), "5000000"),
    "exchange-changed": ("exchange/entries/hew-changed/engine.hew", "main", [],
                         ("exchange/change/cases.py", "changed-day"),
                         "5000000"),
}
# hew built another way, as a row of its own. A pool breaks the game's rules.
ALSO = {"binary-trees": [("hew, pool", ["-DHEW_POOL"])]}
# The hash of an answer known from outside: 10,000 digits of pi, as the game
# lays them out, checked against a published million. And binary-trees at 21,
# as the Rust entry with a `Box` for each node prints it. And the exchange, as
# its model.py has it, which takes most of a minute.
KNOWN = {
    "pidigits":
        "bdfa7b6c756d96492f472f97aee9cc139bee954d271eacedfd7ace5d2875f06c",
    "binary-trees":
        "341de11a51feab3d8122b4b5d6a68b038a2d14434aa9bc2372f39300bf5f48e1",
    "exchange":
        "29747ca907919b235c6baaef109ead5e592603052aba3ed456eb0fc678fb3aaa",
    "exchange-changed":
        "99fef860116473be21ebaea2dae9e9a962fffe59c310687c5cab5282f3776773",
}
# name: the family's directory in --satlib. A row is the total over its
# instances, the best of N totals.
SATLIB = {
    "satlib-uf250": "UF250.1065.100",
    "satlib-uuf250": "UUF250.1065.100",
}
LIMIT = 10              # seconds an instance
# LRAT proofs of SATLIB's uuf250, NAME.lrat in --proofs for each NAME.cnf.
# The row is as for a family. Each checker must say this line on every one,
# which shows that they take these proofs and not that they refuse bad ones:
# `lrat/corrupt.py` is for that.
LRAT = "lrat-uuf250"
LRAT_LIMIT = 60
VERIFIED = {"hew": b"VERIFIED", "lrat-check": b"c VERIFIED",
            "cake_lpr": b"s VERIFIED UNSAT"}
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
    "pidigits": [
        ("C gcc #1, 2011, GMP", "pidigits_1_gcc", ["10000"]),
        ("C gcc #4, 2011, GMP", "pidigits_4_gcc", ["10000"]),
        ("Rust #1, num-bigint", "pidigits_rust1", ["10000"]),
        ("Rust #2, ibig", "pidigits_rust2", ["10000"]),
        ("Go #8, math/big", "pidigits_go", ["10000"])],
    # The game wants every node allocated on its own. A pool breaks that and
    # threads do something else, so both are labelled: not like for like.
    # Nor is 2011, when the rules built each tree twice.
    "binary-trees": [
        ("C, our transliteration", "bt_c", ["21"]),
        ("Rust #5, Box", "bt_hanabi_rust5", ["21"]),
        ("Rust #3, Rc", "bt_hanabi_rust3", ["21"]),
        ("Rust #4, StaticRc", "bt_hanabi_rust4", ["21"]),
        ("Go #1, GC", "bt_hanabi_go1", ["21"]),
        ("Go #2, GC, threads", "bt_hanabi_go2", ["21"]),
        ("C #2, Zerfas, pool, threads", "bt_hanabi_c2", ["21"]),
        ("C gcc #1, 2011, 2x trees", "bt_2011_gcc1", ["21"]),
        ("C++ g++ #2, 2011, 2x trees", "bt_2011_gpp2", ["21"]),
        ("C gcc #5, 2011, 2x trees, threads", "bt_2011_gcc5", ["21"]),
        ("C++ g++ #5, 2011, 2x trees, pool", "bt_2011_gpp5", ["21"]),
        ("C gcc #7, 2011, 2x trees, pool, threads", "bt_2011_gcc7", ["21"])],
    # hew's carries what its contract needs to say that the items are the same
    # ones, so the like for like row is the one that carries it too.
    "heapsort": [
        ("C, qsort", "hs_c", ["qsort"]),
        ("C, heapsort", "hs_c", ["heap"]),
        ("C, heapsort, our transliteration", "hs_c", ["named"])],
    "lru": [
        ("Rust #1, Rc links, hashbrown", "lru_rust1", ["1000", "3000000"]),
        ("Rust #2, VecDeque", "lru_rust2", ["1000", "3000000"]),
        ("Rust #3, IndexMap", "lru_rust3", ["1000", "3000000"]),
        ("Rust, hashlink, unsafe", "lru_rust0", ["1000", "3000000"]),
        ("Go #3, container/list", "lru_go3", ["1000", "3000000"])],
    "exchange": [
        (f"{lang} #{n}", f"exchange_{lang.lower()}-{n}", [])
        for lang in ("C", "Rust", "Go") for n in (1, 2)],
    "exchange-changed": [
        (lang, f"exchange_{lang.lower()}-changed", [])
        for lang in ("C", "Rust", "Go")],
    "satlib-uf250": [("MiniSat", "minisat", ["INPUT"])],
    "satlib-uuf250": [("MiniSat", "minisat", ["INPUT"])],
    LRAT: [("lrat-check", "lrat-check", []),
           ("cake_lpr", "cake_lpr",
            ["--CML_HEAP_SIZE=2000", "--CML_STACK_SIZE=1000"])],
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


def once(cmd, inp, out, limit=None):
    with open(inp or os.devnull, "rb") as i, open(out, "wb") as o:
        t = time.perf_counter()
        p = subprocess.Popen(cmd, stdin=i, stdout=o, stderr=subprocess.DEVNULL)
        timer = threading.Timer(limit, p.kill) if limit else None
        if timer:
            timer.start()
        _, status, use = os.wait4(p.pid, 0)
        t = time.perf_counter() - t
        if timer:
            timer.cancel()
    return t, use.ru_utime + use.ru_stime, use.ru_maxrss // 1024, status


def modern(text):
    """binary-trees as 2011 printed it, in today's words. Trees came in
       pairs then, and a check was -1 a tree and not the nodes in it. What
       does not fit that is left as it is, and so is wrong."""
    out = []
    for line in text.splitlines():
        m = re.fullmatch(r"(\d+\t trees|stretch tree|long lived tree)"
                         r" of depth (\d+)\t check: -(\d+)", line)
        if not m:
            return text
        what, depth, check = m[1], int(m[2]), int(m[3])
        n = int(what.split("\t")[0]) if "\t" in what else 1
        if check != n or "\t" in what and n % 2:
            return text
        if "\t" in what:
            n //= 2
            what = f"{n}\t trees"
        out.append(f"{what} of depth {depth}\t check: "
                   f"{n * (2 ** (depth + 1) - 1)}\n")
    return "".join(out)


def answer(name, path):
    """What the outputs must agree on. fannkuch's formats differ, so there
       it is the checksum and the maximum."""
    if name == "binary-trees":
        with open(path) as f:
            return hashlib.sha256(modern(f.read()).encode()).hexdigest()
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


def clauses(path):
    out, one = [], []
    with open(path) as f:
        for line in f:
            if line.startswith("%"):
                break
            if not line.startswith(("c", "p")):
                for x in map(int, line.split()):
                    if x:
                        one.append(x)
                    else:
                        out.append(one)
                        one = []
    return out


def models(cnf, out):
    """Whether the `v` lines satisfy every clause of the file."""
    with open(out) as f:
        true = {int(x) for line in f if line.startswith("v ")
                for x in line.split()[1:]}
    return all(true.intersection(c) for c in clauses(cnf))


def family(files, field, runs, out):
    """Total the implementations over the instances, interleaved. Gives
       each its best total, how many ran out of time, and whether all its
       answers were right: the same verdict as every other that finished,
       and for hew a model that holds."""
    best, late, wrong = {}, {}, set()
    for r in range(runs):
        total = {label: (0, 0, 0) for label, _ in field}
        slow = dict.fromkeys(total, 0)
        for cnf in files:
            said = {}
            for label, cmd in field:
                hew = label.startswith("hew")
                argv = cmd if hew else [cnf if x == "INPUT" else x for x in cmd]
                wall, cpu, mb, status = once(argv, cnf if hew else None, out,
                                             LIMIT)
                code = os.waitstatus_to_exitcode(status)
                if code == -9 or wall >= LIMIT:
                    slow[label] += 1
                    wall = LIMIT
                elif code not in (10, 20) or \
                        hew and code == 10 and not models(cnf, out):
                    wrong.add(label)
                else:
                    said[label] = code
                w, c, m = total[label]
                total[label] = (w + wall, c + cpu, max(m, mb))
            if len(set(said.values())) > 1:
                wrong.update(said)
        for label, t in total.items():
            if label not in best or t < best[label]:
                best[label], late[label] = t, slow[label]
    return best, late, wrong


def checkers(files, proofs, field, runs, tmp):
    """As `family`, for proof checkers: the best totals, and who did not
       say verified every time, in time."""
    best, wrong = {}, set()
    joined, out = os.path.join(tmp, "joined"), os.path.join(tmp, "out")
    for _ in range(runs):
        total = {label: (0, 0, 0) for label, _ in field}
        for cnf in files:
            stem = os.path.basename(cnf)[:-len(".cnf")]
            proof = os.path.join(proofs, stem + ".lrat")
            # hew reads one stream. Written before any clock starts, and in
            # pieces, so that our own peak stays below theirs.
            with open(joined, "wb") as j:
                j.write(b"%d\n" % os.path.getsize(cnf))
                for part in (cnf, proof):
                    with open(part, "rb") as f:
                        shutil.copyfileobj(f, j)
            for label, cmd in field:
                hew = label == "hew"
                wall, cpu, mb, _ = once(cmd if hew else [*cmd, cnf, proof],
                                        joined if hew else None, out,
                                        LRAT_LIMIT)
                with open(out, "rb") as f:
                    if VERIFIED[label] not in f.read().splitlines() \
                            or wall >= LRAT_LIMIT:
                        wrong.add(label)
                w, c, m = total[label]
                total[label] = (w + wall, c + cpu, max(m, mb))
        for label, t in total.items():
            best[label] = min(best.get(label, t), t)
    return best, wrong


def keep(rows, head, name, size, label, wall, cpu, mb):
    # A child starts as a copy of this process, so a peak no higher than
    # ours says nothing about it.
    if mb <= resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024:
        mb = ""
    rows.append({**head, "benchmark": name, "size": size,
                 "implementation": label, "wall_s": f"{wall:.4f}",
                 "cpu_s": f"{cpu:.4f}", "peak_mb": mb})


def show(rows):
    for name in dict.fromkeys(r["benchmark"] for r in rows):
        mine = [r for r in rows if r["benchmark"] == name]
        # A family's note goes on to say who ran out of time.
        like = lambda r: (r["machine"], r["size"], r["note"].split(";")[0])
        ours = [r for r in mine if r["implementation"] == "hew"]
        new = (ours or mine)[-1]
        last = {}
        for r in mine:
            who = r["implementation"]
            if like(r) == like(new) and (
                    who.startswith("hew") or who not in last
                    or float(r["wall_s"]) < float(last[who]["wall_s"])):
                last[who] = r
        last = list(last.values())
        hew = float(new["wall_s"]) if ours else None
        print(f"\n{name}, size {new['size']}, at {new['commit']}")
        for r in sorted(last, key=lambda r: float(r["wall_s"])):
            rel = f"{float(r['wall_s']) / hew:5.2f}x" if hew else ""
            print(f"  {r['implementation']:39} {float(r['wall_s']):7.3f} s "
                  f"{rel}  cpu {float(r['cpu_s']):7.3f} s  "
                  + (f"{r['peak_mb']:>4} MB" if r["peak_mb"] != "" else ""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rivals", default="")
    ap.add_argument("--satlib", default="")
    ap.add_argument("--proofs", default="")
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
        for name in a.names or [*BENCH, *SATLIB, LRAT]:
            if name == LRAT:
                d = os.path.join(a.satlib, SATLIB["satlib-uuf250"])
                if not (a.satlib and a.proofs and os.path.isdir(d)):
                    continue
                files = sorted(os.path.join(d, f) for f in os.listdir(d)
                               if f.endswith(".cnf"))
                exe = os.path.join(tmp, "hew")
                hewc.build(os.path.join(HERE, "lrat", "lrat.hew"),
                           "main", exe)
                field = [("hew", [exe])]
                for label, f, extra in RIVALS[name]:
                    p = os.path.join(a.rivals, f)
                    if a.rivals and os.path.exists(p):
                        field.append((label, [p, *extra]))
                best, wrong = checkers(files, a.proofs, field, a.runs, tmp)
                for label, t in best.items():
                    if label in wrong:
                        print(f"{name}: {label} gave the wrong answer")
                        bad += 1
                        continue
                    keep(rows, head, name, str(len(files)), label, *t)
                continue
            if name in SATLIB:
                d = os.path.join(a.satlib, SATLIB[name])
                if not a.satlib or not os.path.isdir(d):
                    continue
                files = sorted(os.path.join(d, f) for f in os.listdir(d)
                               if f.endswith(".cnf"))
                exe = os.path.join(tmp, "hew")
                hewc.build(os.path.join(HERE, "satlib", "satlib.hew"),
                           "main", exe)
                own = os.path.join(tmp, "checked")
                hewc.build(os.path.join(HERE, "satlib", "checked.hew"),
                           "main", own)
                field = [("hew", [exe]),
                         ("hew, checking its own proofs", [own])]
                for label, f, extra in RIVALS[name]:
                    p = os.path.join(a.rivals, f)
                    if a.rivals and os.path.exists(p):
                        field.append((label, [p, *extra]))
                best, late, wrong = family(files, field, a.runs,
                                           os.path.join(tmp, "out"))
                for label, (wall, cpu, mb) in best.items():
                    if label in wrong:
                        print(f"{name}: {label} gave the wrong answer")
                        bad += 1
                        continue
                    note = "; ".join(x for x in (
                        a.note, f"{late[label]} over {LIMIT} s"
                        if late[label] else "") if x)
                    keep(rows, {**head, "note": note}, name, str(len(files)),
                         label, wall, cpu, mb)
                continue
            src, entry, args, given, size = BENCH[name]
            exe, inp = os.path.join(tmp, "hew"), None
            if isinstance(given, bytes):
                inp = os.path.join(tmp, f"{name}.in")
                with open(inp, "wb") as f:
                    f.write(given)
            elif isinstance(given, tuple):
                subprocess.run([sys.executable, os.path.join(HERE, given[0]),
                                tmp, given[1]], check=True)
                inp = os.path.join(tmp, given[1] + ".in")
            elif given:
                if not os.path.exists(fasta):
                    print(f"{name}: needs {fasta or 'fasta_1_gcc'} for input")
                    bad += 1
                    continue
                inp = os.path.join(tmp, f"fasta{given}")
                if not os.path.exists(inp):
                    with open(inp, "wb") as f:
                        subprocess.run([fasta, str(given)], stdout=f,
                                       check=True)
            hewc.build(os.path.join(HERE, src), entry, exe)
            field = [("hew", [exe, *args])]
            for label, flags in ALSO.get(name, ()):
                own = os.path.join(tmp, f"hew{len(field)}")
                hewc.build(os.path.join(HERE, src), entry, own, flags)
                field.append((label, [own, *args]))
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
            right = KNOWN.get(name) or max(votes, key=votes.count)
            for label, (wall, cpu, mb, _) in best.items():
                if got[label] is False or got[label] != right:
                    print(f"{name}: {label} gave the wrong answer")
                    bad += 1
                    continue
                keep(rows, head, name, size, label, wall, cpu, mb)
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
