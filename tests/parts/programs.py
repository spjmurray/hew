"""The C backend: the benchmark programs, memory, and trees let go."""
import os
import subprocess
import sys
import tempfile

from common import ROOT, case
from programs import KEPT, ROOM
import hewc

FANNKUCH = os.path.join(ROOT, "benchmarks", "fannkuch", "fannkuch.hew")


with tempfile.TemporaryDirectory() as _t:
    _exe = os.path.join(_t, "fk")
    hewc.build(FANNKUCH, "fannkuch", _exe)

    def _run(*a, **env):
        return subprocess.run([_exe, *a], text=True, capture_output=True,
                              env={**os.environ, **env})
    _g = _run("7", "5040")
    case("compiled fannkuch gives the game's answer",
         _g.stdout == "fannkuch(7, 5040) = Tally "
                      "{even: 9368, odd: 9140, max: 16}\n", _g.stdout)
    _g = _run("13", "5")
    case("a compiled entry point checks its `requires`",
         _g.returncode == 1 and "precondition" in _g.stderr, _g.stderr)
    _g = _run("-1", "5")
    case("a compiled entry point checks its arguments fit",
         _g.returncode == 1 and "does not fit" in _g.stderr, _g.stderr)
    _g = _run("12", "479001600", HEW_DEADLINE_MS="20")
    case("a compiled loop is interrupted at its back-edge",
         _g.returncode == 1 and "interrupted" in _g.stderr, _g.stderr)

    SUDOKU = os.path.join(ROOT, "benchmarks", "sudoku", "sudoku.hew")
    _s = os.path.join(_t, "sud")
    hewc.build(SUDOKU, "sudoku", _s)

    def _solve(clues, *a):
        return subprocess.run([_s, f"[{', '.join(clues)}]", *a], text=True,
                              capture_output=True)
    _clues = ("1000070900300200080096005000053009000100800026000040003000000"
              "10040000007007000300")
    _want = ("1628574935341296787896435214753129869135867426287941353564782"
             "19241935867897261354")
    for _first in "01":
        _g = _solve(_clues, "2", _first)
        case(f"compiled CDCL solves a hard Sudoku, guessing {_first} first",
             "status: 1" in _g.stdout
             and f"grid: [{', '.join(_want)}]" in _g.stdout, _g.stdout)
    _g = _solve("11" + _clues[2:], "1", "0")
    case("compiled CDCL reports an impossible Sudoku",
         "status: 0" in _g.stdout, _g.stdout + _g.stderr)
    _g = _solve(_clues[:80], "1", "0")
    case("a compiled entry point checks a list's length",
         _g.returncode == 1 and "precondition" in _g.stderr, _g.stderr)
    for _bad in ("[1, 2", "1, 2]", "[1,, 2]", "[1, x]", "[1, 2,]", "[-1]"):
        _g = subprocess.run([_s, _bad, "1", "0"], text=True,
                            capture_output=True)
        case(f"a compiled entry point refuses the list {_bad!r}",
             _g.returncode == 1 and "an argument" in _g.stderr, _g.stderr)

    # The Benchmarks Game programs, on a small FASTA with known answers.
    _fa = (b">ONE a\nGGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGGGAGGCCGAGGCGGGCGGA\n"
           b"TCACC\n>TWO b\ncttBtatcatatgctaKggNcataaaSatg\n>THREE c\n"
           b"GGTATTTTAATTTATAGTGGTATTTTAATTTATAGTGGTACC\n")
    for _name, _expect in (
            ("revcomp", b">ONE a\nGGTGATCCGCCCGCCTCGGCCTCCCAAAGTGCTGGGATTACAGGC"
                        b"GTGAGCCACCGCGCC\nCGGCC\n>TWO b\nCATSTTTATGNCCMTAGCAT"
                        b"ATGATAVAAG\n>THREE c\nGGTACCACTATAAATTAAAATACCACTAT"
                        b"AAATTAAAATACC\n"),
            ("knucleotide", b"3\tGGT\n3\tGGTA\n2\tGGTATT\n2\tGGTATTTTAATT\n"
                            b"2\tGGTATTTTAATTTATAGT\n")):
        _p = os.path.join(ROOT, "benchmarks", _name, _name + ".hew")
        _b = os.path.join(_t, _name)
        hewc.build(_p, "main", _b)
        _c = subprocess.run([_b], input=_fa, capture_output=True)
        _i = subprocess.run([sys.executable, os.path.join(
            ROOT, "interpreter", "hew.py"), "run", _p, "main"], input=_fa,
            capture_output=True)
        case(f"{_name}: compiled, the right answer",
             _c.returncode == 0 and _c.stdout.endswith(_expect),
             str(_c.stdout) + str(_c.stderr))
        case(f"{_name}: interpreted, the same bytes",
             _i.stdout == _c.stdout and _i.returncode == 0,
             str(_i.stdout) + str(_i.stderr)[-300:])
    # And longer than they read at a time, so that a header, a sequence and
    # the end of one each fall across two reads somewhere.
    import random as _random
    _r = _random.Random(3)
    _long = [(_h, "".join(_r.choice("ACGTacgtNK") for _ in range(_n)))
             for _h, _n in ((">ONE", 65529), (">TWO", 7), (">TWO b", 131000),
                            (">THREE", 200003), (">FOUR", 65537))]
    _fold = lambda x: "".join(x[i:i + 60] + "\n" for i in range(0, len(x), 60))
    _fa2 = "".join(_h + "\n" + _fold(_x) for _h, _x in _long).encode()
    _turn = str.maketrans("ACGTacgtNK", "TGCATGCANM")
    _d = subprocess.run([os.path.join(_t, "revcomp")], input=_fa2,
                        capture_output=True)
    case("revcomp: longer than one read", _d.stdout.decode() == "".join(
        _h + "\n" + _fold(_x.translate(_turn)[::-1]) for _h, _x in _long),
         str(len(_d.stdout)))
    _d = subprocess.run([os.path.join(_t, "knucleotide")], input=_fa2,
                        capture_output=True)
    # N is read as the G it shares two bits with, and K as C.
    _x = _long[3][1].upper().translate(str.maketrans("NK", "GC"))
    case("knucleotide: longer than one read", [
        _l for _l in _d.stdout.decode().splitlines() if "\t" in _l] == [
        f"{sum(_x.startswith(_q, i) for i in range(len(_x)))}\t{_q}"
        for _q in ("GGT", "GGTA", "GGTATT", "GGTATTTTAATT",
                   "GGTATTTTAATTTATAGT")], _d.stdout)

    # Its counts as tasks print what they print in turn.
    hewc.build(os.path.join(ROOT, "rigs", "threads", "knucleotide.hew"),
               "main", _b)
    _i = subprocess.run([_b], input=_fa, capture_output=True)
    case("knucleotide, a task for each count: the same bytes",
         _i.returncode == 0 and _i.stdout == _c.stdout,
         str(_i.stdout) + str(_i.stderr)[-300:])

    # pidigits, on the game's own sample; and more digits than there are
    # terms for is a failure, not a short answer that looks like success.
    _p = os.path.join(ROOT, "benchmarks", "pidigits", "pidigits.hew")
    _b = os.path.join(_t, "pidigits")
    hewc.build(_p, "main", _b)
    _want = b"3141592653\t:10\n5897932384\t:20\n6264338   \t:27\n"
    _c = subprocess.run([_b], input=b"27\n", capture_output=True)
    case("pidigits: compiled, the right answer",
         _c.returncode == 0 and _c.stdout == _want,
         str(_c.stdout) + str(_c.stderr))
    _i = subprocess.run([sys.executable, os.path.join(
        ROOT, "interpreter", "hew.py"), "run", _p, "main"], input=b"27\n",
        capture_output=True)
    case("pidigits: interpreted, the same bytes",
         _i.stdout == _want and _i.returncode == 0,
         str(_i.stdout) + str(_i.stderr)[-300:])
    _c = subprocess.run([_b], input=b"40000\n", capture_output=True)
    case("pidigits: running out of terms is reported", _c.returncode == 1,
         str(_c.returncode))

    # binary-trees, on the published answer for depth 10. The interpreter is
    # given the least there is, which any smaller depth is rounded up to.
    _p = os.path.join(ROOT, "benchmarks", "binarytrees", "binarytrees.hew")
    _b = os.path.join(_t, "binarytrees")
    hewc.build(_p, "main", _b)
    _c = subprocess.run([_b], input=b"10\n", capture_output=True)
    case("binary-trees: compiled, the right answer", _c.stdout ==
         b"stretch tree of depth 11\t check: 4095\n"
         b"1024\t trees of depth 4\t check: 31744\n"
         b"256\t trees of depth 6\t check: 32512\n"
         b"64\t trees of depth 8\t check: 32704\n"
         b"16\t trees of depth 10\t check: 32752\n"
         b"long lived tree of depth 10\t check: 2047\n"
         and _c.returncode == 0, str(_c.stdout) + str(_c.stderr))
    hewc.build(_p, "main", _b + "_pool", ["-DHEW_POOL",
                                          "-fsanitize=address,undefined"])
    _pool = subprocess.run([_b + "_pool"], input=b"10\n", capture_output=True)
    case("binary-trees: with a pool, the same bytes",
         _pool.stdout == _c.stdout and _pool.returncode == 0,
         str(_pool.stderr)[-300:])
    # All of its memory from one block, with a limit.
    hewc.build(_p, "main", _b + "_arena", ["-DHEW_ARENA",
                                           "-fsanitize=address,undefined"])
    for _mb, _want in (("1", (_c.stdout, 0, b"")),
                       ("0", (b"", 1, b"HEW_MEMORY_MB is not a size"))):
        _a = subprocess.run([_b + "_arena"], input=b"10\n", capture_output=True,
                            env={**os.environ, "HEW_MEMORY_MB": _mb})
        case(f"binary-trees: in an arena of {_mb} MB",
             (_a.stdout, _a.returncode) == _want[:2] and _want[2] in _a.stderr,
             str(_a.returncode) + str(_a.stderr)[-300:])
    _a = subprocess.run([_b + "_arena"], input=b"16\n", capture_output=True,
                        env={**os.environ, "HEW_MEMORY_MB": "1"})
    case("binary-trees: more than its arena holds is refused",
         _a.returncode == 1 and b"out of memory" in _a.stderr,
         str(_a.returncode) + str(_a.stderr)[-300:])
    # Asking for memory, and being told there is none.
    _k = os.path.join(_t, "room.hew")
    with open(_k, "w") as _f:
        _f.write(ROOM)
    for _flag, _mb, _args, _want in (
            ([], "5", ("4000000", "4294967295"), 4000000),
            (["-DHEW_ARENA"], "5", ("500", "9"), 500),
            (["-DHEW_ARENA"], "5", ("4000000", "4294967295"), 1048576),
            (["-DHEW_TASKS"], "5", ("500", "9"), 500),
            (["-DHEW_TASKS"], "5", ("4000000", "4294967295"), 1179648)):
        hewc.build(_k, "go", _b + "_room", _flag + [
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
        _a = subprocess.run([_b + "_room", *_args], capture_output=True,
                            text=True, env={**os.environ, "HEW_MEMORY_MB": _mb})
        case(f"make_room: {_flag} {_args} holds {_want}", _a.returncode == 0
             and _a.stdout.strip() == f"go({', '.join(_args)}) = {_want}",
             _a.stdout + _a.stderr[-300:])
    _a = subprocess.run([sys.executable, os.path.join(
        ROOT, "interpreter", "hew.py"), "run", _k, "go", "500", "9"],
        capture_output=True, text=True)
    case("make_room: interpreted, the same", "go(500, 9) = 500" in _a.stdout,
         _a.stdout + _a.stderr[-300:])
    with open(os.path.join(_t, "rt.h"), "w") as _f:
        _f.write("#define _GNU_SOURCE" + hewc.RUNTIME)
    for _way in ("-DHEW_ARENA", "-DHEW_TASKS"):
        subprocess.run(["cc", "-O1", "-g", "-w", "-std=gnu11", _way,
                        "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all", "-I", _t, "-pthread",
                        os.path.join(ROOT, "tests", "c", "arena.c"),
                        "-o", _b + "_blocks"], check=True)
        for _mb in ("2", "6", "20"):
            _a = subprocess.run([_b + "_blocks", _mb, "50000"], text=True,
                                capture_output=True,
                                env={**os.environ, "HEW_MEMORY_MB": _mb})
            case(f"{_way} of {_mb} MB: no block is in another, and all come back",
                 _a.returncode == 0 and "whole again yes" in _a.stdout,
                 _a.stdout + _a.stderr[-300:])


    # A loop that keeps no tree lets a pass's memory go at once, and one that
    # does keep one must not. The second build is told that none does.
    _k = os.path.join(_t, "kept.hew")
    with open(_k, "w") as _f:
        _f.write(KEPT)
    _keeps, _said = hewc.Emitter.keeps_nothing, []
    for _rule in (_keeps, lambda *_: True):
        hewc.Emitter.keeps_nothing = _rule
        try:
            hewc.build(_k, "go", _b + "_kept",
                       ["-DHEW_ARENA", "-fsanitize=address,undefined"])
            hewc.build(_k, "go", _b + "_kept.c")
        finally:
            hewc.Emitter.keeps_nothing = _keeps
        _a = subprocess.run([_b + "_kept", "5"], capture_output=True, text=True,
                            env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0"})
        _said.append((_a, open(_b + "_kept.c").read().count("HEW_PASSED(")
                          - hewc.RUNTIME.count("HEW_PASSED(")))
    (_a, _n), (_z, _m) = _said
    case("an arena: a pass's trees go, and a kept one stays",
         _a.stdout.strip() == "go(5) = 2162" and _n == 2,
         f"{_n} {_a.stdout}{_a.stderr[-300:]}")
    case("an arena: letting a kept tree go is caught",
         _z.returncode != 0 and "use-after-poison" in _z.stderr and _m > _n,
         f"{_m} {_z.returncode} {_z.stderr[-300:]}")
    _c = subprocess.run([_b], input=b"0\n", capture_output=True)
    _i = subprocess.run([sys.executable, os.path.join(
        ROOT, "interpreter", "hew.py"), "run", _p, "main"], input=b"0\n",
        capture_output=True)
    case("binary-trees: interpreted, the same bytes",
         _i.stdout == _c.stdout and _c.stdout and _i.returncode == 0,
         str(_i.stdout) + str(_i.stderr)[-300:])
    _c = subprocess.run([_b], input=b"26\n", capture_output=True)
    case("binary-trees: too deep is refused", _c.returncode == 1,
         str(_c.returncode))
