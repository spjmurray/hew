"""What each way of running out of memory costs the programs there are.

    python3 rigs/memory/cost.py [PROGRAM...]

For every benchmark: which functions allocate, from the C that hewc writes, and
so would have to declare `Exhausted`; which do so without an operation in the
source to blame; and what declaring it does to the proofs. `room` stands for an
allocation: a call that may fail, once in each function that allocates.
"""
import copy
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                      # noqa: E402
from hewast import Block, Call, FailVariant, FnDecl, Lit, Name, Within  # noqa: E402
from hewmod import load, program                                 # noqa: E402
from hewrun import Checker, walk                                 # noqa: E402
from hewvc import verify                                         # noqa: E402

B = os.path.join(ROOT, "benchmarks")
PROGRAMS = [
    "binarytrees/binarytrees.hew", "knucleotide/knucleotide.hew",
    "pidigits/pidigits.hew", "revcomp/revcomp.hew", "vacid/heapsort.hew",
    "lru/lru.hew", "satlib/satlib.hew", "lrat/lrat.hew",
    "exchange/entries/hew-2/engine.hew"]
GROWS, COPIES = r"_room\(|S\d+_new\(", r"\w_copy\(&"


def allocators(path):
    """{function: (does it grow, does it copy)}, all functions, the calls."""
    decls, checker = program(path)
    # hewc proves nothing here: `Emitter` is asked for the C alone.
    em = hewc.Emitter(decls, checker, path)
    em.main("main")
    named = {c: n for (n, _), c in em.done.items()}
    own, calls = {}, {}
    for text in em.fn_c:
        m = re.search(r"^static .*?(f\d+_\w+)\(.*\{$", text, re.M)
        if not m:
            continue
        me, body = named[m[1]], text[m.end():]
        g, c = own.get(me, (False, False))
        own[me] = (g or bool(re.search(GROWS, body)),
                   c or bool(re.search(COPIES, body)))
        calls.setdefault(me, []).extend(
            named[x] for x in re.findall(r"\b(f\d+_\w+)\(", body))
    direct = {f for f, v in own.items() if any(v)}
    reach, more = set(direct), True
    while more:
        new = {f for f in own if f not in reach
               and any(x in reach for x in calls[f])}
        reach |= new
        more = bool(new)
    return own, direct, reach, calls


def told(checker):
    obs = verify(checker)
    return (len(obs), sum(o.result.kind != "PROVED" for o in obs),
            sum(max(o.result.cost, 0) for o in obs))


def failing(path, direct, reach):
    """The program with `Exhausted` in the row of all that can run out."""
    decls = copy.deepcopy(load(path))
    # `main` does not reach everything in the file, and all of it is checked.
    reach, size = set(reach), -1
    while size != len(reach):
        size = len(reach)
        reach |= {d.name for d in decls if isinstance(d, FnDecl) and d.body
                  and any(isinstance(x, Call) and isinstance(x.fn, Name)
                          and x.fn.id in reach for x in walk(d.body))}
    row = lambda line: FailVariant("Exhausted", [], Lit(True, line), line)
    for d in decls:
        if isinstance(d, FnDecl) and d.body is not None and d.name in reach:
            d.fails = d.fails + [row(d.line)]
            if d.name in direct:
                d.body.stmts.insert(0, Call(Name("room", d.line), [], d.line))
    decls.append(FnDecl("room", [], copy.deepcopy(next(
        d.ret for d in decls if isinstance(d, FnDecl) and d.name == "main")),
        [], [], None, [], [row(0)], None, [], None, 0))
    c = Checker(decls, path)
    c.check()
    return c


def budgeted(path):
    """The program with one budget, about the whole of `main`."""
    decls = copy.deepcopy(load(path))
    for d in decls:
        if isinstance(d, FnDecl) and d.name == "main":
            d.body = Block([Within(Lit(1000, d.line), d.body,
                                   Block([Lit(1, d.line)], d.line), d.line)],
                           d.line)
            if "clock.deadline" not in d.uses:
                d.uses = d.uses + ["clock.deadline"]
    c = Checker(decls, path)
    c.check()
    return c


def main():
    total = [0] * 5
    print("functions: all, allocating themselves, only by copying a value, "
          "needing the row; calls to those")
    for p in sys.argv[1:] or PROGRAMS:
        path = os.path.join(B, p)
        own, direct, reach, calls = allocators(path)
        mine = {f for f in own if "@" not in f}
        silent = {f for f in mine & direct if own[f] == (False, True)}
        # A hewc that never takes a value at its last use, but copies it.
        was = hewc.Deaths.go
        hewc.Deaths.go = lambda self, n, live: live
        try:
            other = allocators(path)[2] & mine
        finally:
            hewc.Deaths.go = was
        sites = sum(x in reach for f in mine for x in calls[f])
        row = [len(mine), len(mine & direct), len(silent), len(mine & reach),
               sites]
        total = [a + b for a, b in zip(total, row)]
        print(f"\n{p}: {row}; the row differs in "
              f"{len(other ^ (reach & mine))} with fewer moves", flush=True)
        for what, c in (("as it is", program(path)[1]),
                        ("errors", failing(path, direct & mine, reach & mine)),
                        ("budget", budgeted(path))):
            if c.errors:
                print(f"  {what:9} {len(c.errors)} static errors: "
                      f"{c.errors[0].split(': ', 1)[-1][:150]}", flush=True)
                continue
            n, bad, cost = told(c)
            print(f"  {what:9} {n:5} obligations, {bad} not proved, "
                  f"{cost:9} steps", flush=True)
    print("\nall:", total)


if __name__ == "__main__":
    main()
