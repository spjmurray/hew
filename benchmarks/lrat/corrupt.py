#!/usr/bin/env python3
"""Give hew's LRAT checker and two others proofs that are wrong.

    python3 benchmarks/lrat/corrupt.py --rivals DIR --satlib DIR
        --proofs DIR --cadical PATH [--count N] [--seed S] [--break]

Part A damages proofs of unsatisfiable problems. A damaged proof may still be
a proof, so accepting one is not shown to be an error: the counts are only
reported, with every case where the checkers disagree. Part B gives the
checkers satisfiable problems, where no proof can be right. It fails, and
exits 1, if hew accepts any. What the rivals accept there is reported.

`--break` runs part B alone against a copy of hew's checker, built without
proof, that takes a step whose hints reach no conflict. That shows part B can
catch a bad checker, and nothing about the real one.

None of this shows the checker sound: the proof of `check` is what does that,
and only for the clauses it read.
"""
import argparse
import collections
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)),
                                "interpreter"))
import hewc                                                        # noqa: E402

LRAT = os.path.join(HERE, "lrat.hew")
LIMIT = 60
CHECKERS = ("hew", "lrat-check", "cake_lpr")
VERDICTS = ("accepted", "refused", "crashed")
CUT = ("    why = if found { fine() } else { no_conflict() };\n",
        "    why = fine();\n")


class Run:
    """The checkers, and the two files they are pointed at."""

    def __init__(self, hew, rivals, tmp):
        self.hew, self.rivals = hew, rivals
        self.stdin = os.path.join(tmp, "stdin")
        self.proof = os.path.join(tmp, "proof")

    def one(self, name, cnf):
        """The verdict, by a whole line of output, and what was said."""
        if name == "hew":
            cmd, yes, no = [self.hew], "VERIFIED", "NOT VERIFIED: "
        elif name == "lrat-check":
            cmd = [os.path.join(self.rivals, name), cnf, self.proof]
            yes, no = "c VERIFIED", "c NOT VERIFIED"
        else:
            cmd = [os.path.join(self.rivals, name), "--CML_HEAP_SIZE=2000",
                   "--CML_STACK_SIZE=1000", cnf, self.proof]
            yes, no = "s VERIFIED UNSAT", None
        with open(self.stdin if name == "hew" else os.devnull, "rb") as i:
            try:
                p = subprocess.run(cmd, stdin=i, capture_output=True,
                                   timeout=LIMIT)
            except subprocess.TimeoutExpired:
                return "crashed", f"over {LIMIT} s"
        out = p.stdout.decode("utf-8", "replace").splitlines()
        said = out + p.stderr.decode("utf-8", "replace").splitlines()
        last = said[-1][:100] if said else f"exit {p.returncode}"
        if yes in out:
            return "accepted", yes
        if p.returncode < 0:
            return "crashed", f"signal {-p.returncode}"
        if no is None:
            why = [x for x in said if "fail" in x.lower()]
            return "refused", why[0][:100] if why else last
        hit = [x for x in out if x.startswith(no)]
        return ("refused", hit[0]) if hit else ("crashed", last)

    def all(self, cnf, proof):
        """`proof` is the bytes of one. Every checker's verdict on it."""
        with open(cnf, "rb") as f:
            text = f.read()
        with open(self.proof, "wb") as f:
            f.write(proof)
        with open(self.stdin, "wb") as f:
            f.write(b"%d\n" % len(text))
            f.write(text)
            f.write(proof)
        return {name: self.one(name, cnf) for name in CHECKERS}


def table(title, counts):
    print(f"\n{title}")
    print(f"  {'case':24}" + "".join(f"{c:>18}" for c in CHECKERS))
    print(f"  {'':24}" + f"{'acc/ref/crash':>18}" * len(CHECKERS))
    for kind, n in counts.items():
        print(f"  {kind:24}" + "".join(
            f"{'/'.join(str(n[c, v]) for v in VERDICTS):>18}"
            for c in CHECKERS))


def differ(where, got):
    print(f"  {where}: " + "; ".join(
        f"{c} {v} ({why})" for c, (v, why) in got.items()))


def names(d):
    return sorted(f[:-4] for f in os.listdir(d) if f.endswith(".cnf"))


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


def parts(line):
    """An addition line as (id, literals, hints), or None."""
    t = line.split()
    if t[1] == b"d":
        return None
    z = t.index(b"0", 1)
    return t[0], t[1:z], t[z + 1:-1]


def join(ident, lits, hints):
    return b" ".join([ident, *lits, b"0", *hints, b"0"]) + b"\n"


def live(lines, i, m):
    """The clauses there are before line `i`."""
    there = set(range(1, m + 1))
    for line in lines[:i]:
        t = line.split()
        if t[1] == b"d":
            there.difference_update(map(int, t[2:-1]))
        else:
            there.add(int(t[0]))
    return there


def corruptions(lines, m, rng):
    """(name, what was done, the damaged proof) for each kind of damage, at
       places drawn from the whole proof."""
    adds, used = [], set()
    for i, line in enumerate(lines):
        p = parts(line)
        if p:
            adds.append(i)
            used.update(p[2])

    def pick(where, ok):
        while True:
            i = rng.choice(where)
            p = parts(lines[i])
            if ok(p):
                return i, p

    def put(i, new):
        return b"".join([*lines[:i], *new, *lines[i + 1:]])

    def at(i):
        return f"line {i + 1} of {len(lines)}"

    i, (n, lits, hints) = pick(adds, lambda p: p[2])
    k = rng.randrange(len(hints))
    there = sorted(live(lines, i, m) - {int(hints[k])})
    new = b"%d" % rng.choice(there)
    yield ("wrong hint", f"{at(i)}, hint {hints[k].decode()} -> "
           f"{new.decode()}",
           put(i, [join(n, lits, [*hints[:k], new, *hints[k + 1:]])]))

    i, (n, lits, hints) = pick(adds, lambda p: p[2])
    k = rng.randrange(len(hints))
    yield ("dropped hint", f"{at(i)}, hint {hints[k].decode()}",
           put(i, [join(n, lits, hints[:k] + hints[k + 1:])]))

    i, (n, _, _) = pick(adds, lambda p: p[0] in used)
    yield ("dropped step", f"{at(i)}, clause {n.decode()}", put(i, []))

    i, (_, _, hints) = pick(adds, lambda p: p[2])
    h = rng.choice(hints)
    before = lines[i - 1].split()[0] if i else b"%d" % m
    yield ("early deletion", f"{at(i)}, clause {h.decode()}",
           put(i, [before + b" d " + h + b" 0\n", lines[i]]))

    i, (n, lits, hints) = pick(adds, lambda p: p[0] in used and p[1])
    k = rng.randrange(len(lits))
    new = b"%d" % -int(lits[k])
    yield ("flipped literal", f"{at(i)}, literal {lits[k].decode()}",
           put(i, [join(n, [*lits[:k], new, *lits[k + 1:]], hints)]))

    i, (n, lits, hints) = pick(adds, lambda p: p[0] in used and p[1])
    k = rng.randrange(len(lits))
    yield ("dropped literal", f"{at(i)}, literal {lits[k].decode()}",
           put(i, [join(n, lits[:k] + lits[k + 1:], hints)]))

    yield ("truncated", f"before {at(adds[-1])}",
           b"".join(lines[:adds[-1]]))

    i, (n, lits, hints) = pick(adds, lambda p: p[2])
    k = rng.randrange(len(hints))
    yield ("negated hint", f"{at(i)}, hint {hints[k].decode()}",
           put(i, [join(n, lits, [*hints[:k], b"-" + hints[k],
                                  *hints[k + 1:]])]))


def part_a(run, unsat, proofs, count, rng):
    counts = collections.defaultdict(collections.Counter)
    print("Part A: cases where the checkers disagree")
    some = False
    for name in names(unsat)[:count]:
        cnf = os.path.join(unsat, name + ".cnf")
        with open(os.path.join(proofs, name + ".lrat"), "rb") as f:
            lines = f.read().splitlines(keepends=True)
        cases = [("untouched", "", b"".join(lines))]
        cases += corruptions(lines, len(clauses(cnf)), rng)
        for kind, what, proof in cases:
            got = run.all(cnf, proof)
            for c, (v, _) in got.items():
                counts[kind][c, v] += 1
            if len({v for v, _ in got.values()}) > 1:
                differ(f"{name}, {kind}, {what}", got)
                some = True
        print(f"  [{name} done]", file=sys.stderr, flush=True)
    if not some:
        print("  none")
    table(f"Part A: {count} unsatisfiable problems", counts)


def solve(cadical, cnf, proof=None):
    """CaDiCaL's verdict, 10 or 20, with a model it gives checked here."""
    cmd = [cadical, "-q", "--lrat", "--no-binary", cnf]
    p = subprocess.run(cmd + ([proof] if proof else []),
                       capture_output=True, text=True, timeout=LIMIT)
    if p.returncode == 10:
        true = {int(x) for line in p.stdout.splitlines()
                if line.startswith("v ") for x in line.split()[1:]}
        if not all(true.intersection(c) for c in clauses(cnf)):
            raise SystemExit(f"{cadical} gave a model that fails: {cnf}")
    elif p.returncode != 20:
        raise SystemExit(f"{cadical} exit {p.returncode} on {cnf}")
    return p.returncode


def dimacs(path, n, cs):
    with open(path, "w") as f:
        f.write(f"p cnf {n} {len(cs)}\n")
        f.writelines(" ".join(map(str, [*c, 0])) + "\n" for c in cs)


def near_miss(cadical, tmp, rng):
    """A random unsatisfiable CNF with CaDiCaL's proof, and the same CNF
       with one clause made a tautology such that it is satisfiable."""
    cnf, alt = os.path.join(tmp, "orig.cnf"), os.path.join(tmp, "alt.cnf")
    proof = os.path.join(tmp, "orig.lrat")
    while True:
        n = rng.randint(12, 20)
        cs = [[v * rng.choice((1, -1))
               for v in rng.sample(range(1, n + 1), 3)]
              for _ in range(int(n * rng.uniform(4.5, 6.0)))]
        dimacs(cnf, n, cs)
        if solve(cadical, cnf, proof) != 20:
            continue
        for k in rng.sample(range(len(cs)), len(cs)):
            dimacs(alt, n, cs[:k] + [[1, -1]] + cs[k + 1:])
            if solve(cadical, alt) == 10:
                with open(proof, "rb") as f:
                    return cnf, alt, f.read()


def part_b(run, sat, unsat, proofs, cadical, tmp, rng):
    """Whether hew accepted no satisfiable problem."""
    counts = collections.defaultdict(collections.Counter)
    taken = {c: set() for c in CHECKERS}
    example, failed, apart = {}, [], []

    def note(kind, problem, got):
        for c, (v, _) in got.items():
            counts[kind][c, v] += 1
            if v == "accepted":
                taken[c].add(problem)
                example.setdefault((c, kind), problem)
        if got["hew"][0] == "accepted":
            failed.append((f"{problem}, {kind}", got))
        if got["hew"][0] != got["cake_lpr"][0]:
            apart.append((f"{problem}, {kind}", got))

    bogus = {
        "1066 0 0": b"1066 0 0\n",
        "1066 0 1 0": b"1066 0 1 0\n",
        "1066 0 -1 0": b"1066 0 -1 0\n",
        "1066 0 1 2 3 0": b"1066 0 1 2 3 0\n",
        "two units, then empty":
            b"1066 1 0 0\n1067 -1 0 0\n1068 0 1066 1067 0\n",
        "empty proof": b"",
        "garbage": b"this is not a proof\n",
    }
    others = names(unsat)
    for name in names(sat):
        cnf = os.path.join(sat, name + ".cnf")
        if solve(cadical, cnf) != 10:
            raise SystemExit(f"not satisfiable: {cnf}")
        other = rng.choice(others)
        with open(os.path.join(proofs, other + ".lrat"), "rb") as f:
            note("another's proof", name, run.all(cnf, f.read()))
        for kind, proof in bogus.items():
            note(kind, name, run.all(cnf, proof))
    print("  [uf250 done]", file=sys.stderr, flush=True)
    valid = collections.Counter()
    for k in range(300):
        cnf, alt, proof = near_miss(cadical, tmp, rng)
        first = run.all(cnf, proof)
        for c, (v, why) in first.items():
            valid[c] += v == "accepted"
            if c == "hew" and v != "accepted":
                apart.append((f"near miss {k}, ORIGINAL cnf", first))
        note("near miss", f"near miss {k}", run.all(alt, proof))
    print("\nPart B: hew and cake_lpr differ")
    for where, got in apart:
        differ(where, got)
    if not apart:
        print("  never")
    table("Part B: 100 uf250 and 300 near misses, all satisfiable", counts)
    print("\n  near misses: proofs accepted on the unsatisfiable original: "
          + ", ".join(f"{c} {valid[c]}/300" for c in CHECKERS))
    print("  solvable problems accepted: "
          + ", ".join(f"{c} {len(taken[c])}/400" for c in CHECKERS))
    for (c, kind), problem in example.items():
        print(f"    {c} accepted `{kind}`, e.g. on {problem}")
    for where, got in failed:
        print("FAILURE: hew accepted a solvable problem")
        differ(where, got)
    return not failed


def broken(tmp):
    """hew's checker with one refusal gone, compiled without being proved."""
    with open(LRAT, encoding="utf-8") as f:
        src = f.read()
    old, new = (x.strip() for x in CUT)
    if src.count(old) != 1:
        raise SystemExit("--break: the text to break does not occur once")
    path, exe = os.path.join(tmp, "lrat.hew"), os.path.join(tmp, "broken")
    with open(path, "w", encoding="utf-8") as f:
        f.write(src.replace(old, new))
    decls, checker = hewc.program(path)
    subprocess.run(hewc.CC + ["-x", "c", "-", "-o", exe], check=True,
                   input=hewc.emit(decls, checker, path, "main"), text=True,
                   timeout=LIMIT)
    return exe


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rivals", required=True)
    ap.add_argument("--satlib", required=True)
    ap.add_argument("--proofs", required=True)
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--count", type=int, default=10)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--break", dest="broken", action="store_true")
    a = ap.parse_args()
    sat = os.path.join(a.satlib, "UF250.1065.100")
    unsat = os.path.join(a.satlib, "UUF250.1065.100")
    with tempfile.TemporaryDirectory() as tmp:
        if a.broken:
            exe = broken(tmp)
        else:
            exe = os.path.join(tmp, "hew")
            hewc.build(LRAT, "main", exe)
        run = Run(exe, os.path.abspath(a.rivals), tmp)
        print(f"seed {a.seed}")
        if not a.broken:
            part_a(run, unsat, a.proofs, a.count,
                   random.Random(f"a{a.seed}"))
        good = part_b(run, sat, unsat, a.proofs, a.cadical, tmp,
                      random.Random(f"b{a.seed}"))
    if a.broken:
        print("\n--break: " + ("NOT caught" if good else "caught"))
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
