#!/usr/bin/env python3
"""hew — the lockfile driver.

    hewlock.py commit FILE [LOCK]   record what this release promises
    hewlock.py check  FILE [LOCK]   is the revision allowed?

`check` exits non-zero on any BREAKING finding. A revision that only
narrows what it permits is allowed; anything else is a new name, not a
revision.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewrun import Checker                                          # noqa: E402
import hewmod                                                       # noqa: E402


def prepare(path):
    decls = hewmod.load(path)
    c = Checker(decls, path)
    errs = c.check()
    return decls, c, errs


def main(argv):
    if len(argv) < 3 or argv[1] not in ("commit", "check"):
        print(__doc__)
        return 2
    cmd, path = argv[1], argv[2]
    lock = argv[3] if len(argv) > 3 else os.path.join(
        os.path.dirname(os.path.abspath(path)), hewmod.LOCK)
    try:
        decls, c, errs = prepare(path)
    except hewmod.ModuleError as e:
        print(f"module error: {e}")
        return 1
    if errs:
        print(f"{path}: {len(errs)} static errors; "
              f"a program that does not check promises nothing")
        for e in errs[:4]:
            print(f"  error: {e.split(': ', 1)[-1].splitlines()[0]}")
        return 1

    if cmd == "commit":
        data = hewmod.write_lock(lock, decls, c.sccs(), path)
        n = len(data["declarations"])
        print(f"{lock}: {n} declarations committed")
        for m, dep in sorted(data.get("imports", {}).items()):
            for other, names in sorted(dep.items()):
                print(f"  {m} depends on {other}: {', '.join(names)}")
        for name, rec in sorted(data["declarations"].items()):
            extra = f"  scc={rec['scc']}" if rec.get("scc") else ""
            print(f"  {rec['digest']}  {name}{extra}")
        return 0

    old = hewmod.read_lock(lock)
    if old is None:
        print(f"no {lock}; run `commit` first")
        return 1
    findings = hewmod.variance(c, decls, old)
    breaking = [f for f in findings if f[0] == "BREAKING"]
    print(f"{path} against {os.path.basename(lock)}: "
          f"{len(findings)} change(s), {len(breaking)} breaking\n")
    for sev, name, msg in findings:
        tag = "BREAKING" if sev == "BREAKING" else "ok      "
        print(f"  {tag}  {name}: {msg}")
    if breaking:
        print(f"\n  A revision may only permit a subset of what the previous "
              f"one permitted.\n  {len(breaking)} change(s) permit more. "
              f"That is a new name, not a revision.")
    return 1 if breaking else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
