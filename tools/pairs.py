#!/usr/bin/env python3
"""Turn a trace into refutation/fix pairs.

A pair is two consecutive checks of the same file where the source
changed and at least one obligation that refused the first one is gone
from the second. The prover decides, so nobody has to label these.

    python3 tools/pairs.py                      # pairs as JSON lines
    python3 tools/pairs.py --summary            # what is in the trace
    python3 tools/pairs.py --trace FILE --out pairs.jsonl

Each pair carries the source either side, the diff, and the obligations
cleared. An obligation that merely moved line is still the same
obligation: they are matched on kind and message, never on position.
"""

import argparse
import difflib
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def obligations(record):
    """What refused this check, as a set that survives moving around."""
    return {(f["kind"], f["message"]) for f in record["failures"]}


def pairs(records):
    by_path = {}
    for r in records:
        by_path.setdefault(r["path"], []).append(r)

    for path, runs in sorted(by_path.items()):
        for before, after in zip(runs, runs[1:]):
            if before["sha"] == after["sha"]:
                continue                       # same file, nothing was tried
            cleared = obligations(before) - obligations(after)
            if not cleared:
                continue                       # the edit fixed nothing
            yield {
                "path": path,
                "cleared": [{"kind": k, "message": m} for k, m in sorted(cleared)],
                "still_failing": [{"kind": k, "message": m}
                                  for k, m in sorted(obligations(after))],
                "reached": after["verdict"],
                "before": before["source"],
                "after": after["source"],
                "diff": "".join(difflib.unified_diff(
                    before["source"].splitlines(keepends=True),
                    after["source"].splitlines(keepends=True),
                    fromfile=f"{path}@{before['sha']}",
                    tofile=f"{path}@{after['sha']}")),
                "seconds": [before["seconds"], after["seconds"]],
            }


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--trace", default=os.environ.get("HEW_TRACE")
                    or os.path.join(ROOT, ".hew-trace.jsonl"))
    ap.add_argument("--out", help="write pairs here instead of standard output")
    ap.add_argument("--summary", action="store_true",
                    help="counts rather than the pairs themselves")
    args = ap.parse_args()

    if not os.path.exists(args.trace):
        print(f"no trace at {args.trace} — run checks through tools/trace.py",
              file=sys.stderr)
        return 1

    with open(args.trace) as f:
        records = [json.loads(line) for line in f if line.strip()]

    found = list(pairs(records))

    if args.summary:
        kinds = {}
        for p in found:
            for c in p["cleared"]:
                kinds[c["kind"]] = kinds.get(c["kind"], 0) + 1
        print(f"{len(records)} checks of {len({r['path'] for r in records})} files")
        print(f"{sum(1 for r in records if r['verdict'] == 'proved')} proved")
        print(f"{len(found)} pairs")
        for kind, n in sorted(kinds.items(), key=lambda kv: -kv[1]):
            print(f"  {n:4d} {kind} cleared")
        return 0

    out = open(args.out, "w") if args.out else sys.stdout
    try:
        for p in found:
            out.write(json.dumps(p) + "\n")
    finally:
        if args.out:
            out.close()
            print(f"{len(found)} pairs -> {args.out}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
