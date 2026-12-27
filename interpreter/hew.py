#!/usr/bin/env python3
"""hew command line.

    python3 interpreter/hew.py check FILE.hew      static checks, then the proofs
    python3 interpreter/hew.py run   FILE.hew FN [ARGS...]   check, then call FN

`check` passes only if every obligation is PROVED. Without a solver it
fails: a program nobody could check has not been checked. `hewprove.py`
lists every obligation; this lists the ones that are not proved.

`run` needs only the static checks, because it traps on any obligation
that does not hold.

ARGS are parsed as Python literals (ints, strings, lists). Records and
variants must be constructed by a host driver; see tests/run_tests.py.
"""
import ast
import os
import socket
import stat
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewast import FnDecl, at                            # noqa: E402
from hewmod import ModuleError, program, standard                  # noqa: E402
from hewrun import Interp, HewError, Raised, Record              # noqa: E402


def unproved(path, checker):
    """What stands between this program and a pass."""
    try:
        import z3                                        # noqa: F401
        from hewcache import Proofs
        from hewvc import verify
    except ImportError:
        return ["no solver, so nothing is proved: pip install z3-solver"]
    return [f"{at(path, o.line)}: {o.result.kind} {o.kind} in {o.owner}"
            + (f": {o.note}" if o.note else "")
            for o in verify(checker, written=False, proofs=Proofs(checker))
            if o.result.kind != "PROVED"]


def read(into, most):
    got = os.read(0, most)
    into.extend(Record("Byte", {"b": b}) for b in got)
    return len(got)


def write(xs, lo, hi):
    sys.stdout.flush()
    left = bytes(x.fields["b"] for x in xs[lo:hi])
    while left:
        left = left[os.write(1, left):]
    return True


def up(x, does):
    """What `does` gives, or 0 and `x` is no longer up."""
    try:
        return does(x.fields["id"] - 1) if x.fields["up"] else 0
    except OSError:
        x.fields["up"] = False
        return 0


def dial(address, port):
    try:
        with socket.create_connection((".".join(
                str(b) for b in address.to_bytes(4)), port), 10) as s:
            s.settimeout(None)
            return s.detach() + 1
    except OSError:
        return 0


def hear(c, into, most):
    got = up(c, lambda fd: os.read(fd, min(most, 65536))) or b""
    into.extend(Record("Byte", {"b": b}) for b in got)
    c.fields["up"] = bool(got)
    return len(got)


def put(x, xs, lo, hi):
    left = bytes(b.fields["b"] for b in xs[lo:hi])
    while left and x.fields["up"]:
        left = left[up(x, lambda fd: os.write(fd, left)):]
    return x.fields["up"]


def open_(path):
    try:
        return os.open(bytes(b.fields["b"] for b in path), os.O_WRONLY
                       | os.O_APPEND | os.O_CREAT, 0o600) + 1
    except (OSError, ValueError):
        return 0


def read_open(path):
    """The descriptor and size of an ordinary file, or zeroes."""
    try:
        # Not to wait for whoever writes to a pipe.
        fd = os.open(bytes(b.fields["b"] for b in path),
                     os.O_RDONLY | os.O_NONBLOCK)
    except (OSError, ValueError):
        return Record("Opened", {"id": 0, "size": 0})
    at = os.fstat(fd)
    if not stat.S_ISREG(at.st_mode):
        os.close(fd)
        return Record("Opened", {"id": 0, "size": 0})
    return Record("Opened", {"id": fd + 1, "size": at.st_size})


def read_at(f, at, into, most):
    got = 0
    want = min(most, max(0, f.fields["size"] - at))
    while got < want and f.fields["up"]:
        more = up(f, lambda fd: os.pread(fd, min(want - got, 1 << 30), at + got))
        if not more:
            break
        into.extend(Record("Byte", {"b": b}) for b in more)
        got += len(more)
    # After some were read it is still `up`: the next will meet the failure.
    f.fields["up"] = f.fields["up"] or got > 0
    return got


def shut(id):
    if id:
        os.close(id - 1)
    return True


def sync(f):
    up(f, os.fdatasync)
    return f.fields["up"]


# What `std/` declares and does not define.
HOST = {"io.read": read, "io.write": write, "net.raw_dial": dial,
        "net.raw_hang_up": shut, "net.hear": hear, "net.tell": put,
        "file.raw_open": open_, "file.raw_shut": shut, "file.add": put,
        "file.sync": sync, "file.raw_read_open": read_open,
        "file.raw_read_shut": shut, "file.read_at": read_at}


def main(argv):
    if len(argv) < 3 or argv[1] not in ("check", "run"):
        print(__doc__)
        return 2
    cmd, path = argv[1], argv[2]
    try:
        decls, checker = program(path)
    except ModuleError as e:
        print(f"error: {e}")
        return 1
    errs = checker.errors
    # `run FILE main` is a program: standard output is its own.
    say = sys.stderr if argv[1:2] == ["run"] and argv[3:4] == ["main"] \
        else sys.stdout
    print(f"{path}: {len(decls)} declarations, {len(errs)} static errors",
          file=say)
    # The trusted surface, stated. A body-less `fn` is host-provided and
    # nobody verifies it; DESIGN section 3 says the trusted set is the
    # attack surface, so it is reported rather than left to be noticed.
    # This is a report of fact, not a warning: principle 7.
    trusted = sorted(d.name for d in decls
                     if isinstance(d, FnDecl) and d.body is None)
    if trusted:
        print(f"  trusted (host-provided, unverified): {', '.join(trusted)}",
              file=say)
    for e in errs:
        print(f"  error: {e}")
    if cmd == "check":
        if errs:
            return 1
        bad = unproved(path, checker)
        for b in bad:
            print(f"  error: {b}")
        print("  not proved" if bad else "  proved")
        return 1 if bad else 0
    if errs:
        print("refusing to run: static errors")
        return 1
    fn = argv[3]
    args = [ast.literal_eval(a) for a in argv[4:]]
    it = Interp(decls, path)
    for d in decls:
        if isinstance(d, FnDecl) and standard(d) in HOST:
            it.provide(d.name, HOST[standard(d)])
        if isinstance(d, FnDecl) and standard(d) in ("net.receive", "net.send"):
            it.provide(d.name, getattr(it, standard(d)[4:]))
    try:
        if fn == "main" and not args:
            return it.call(fn, args)
        print(f"{fn}({', '.join(map(repr, args))}) = {it.call(fn, args)}")
    except Raised as r:
        print(f"{fn} raised {r.variant} {r.payload}")
    except HewError as e:
        print(f"runtime error: {e}")
        return 1
    print(f"dynamic checks executed: {it.checks}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
