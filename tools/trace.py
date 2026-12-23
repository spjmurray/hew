#!/usr/bin/env python3
"""Record every check, so the refutations and their fixes are not thrown away.

A proved program teaches syntax. What teaches the language is the pair
either side of a failed check: the program, the obligation that refused
it, and the edit that cleared it. hew can generate those without a human
in the loop, because the prover is the oracle — but only if somebody
writes them down as they go, which is what this does.

Use it exactly as you would hew.py. Output and exit status pass through
untouched, so it is safe to put in a workflow:

    python3 tools/trace.py check examples/stack.hew
    python3 tools/trace.py run   examples/stack.hew demo

Each call appends one JSON record to the trace (default .hew-trace.jsonl,
or $HEW_TRACE) holding the source as it stood, the verdict, and every
obligation that failed. tools/pairs.py turns a trace into the pairs.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
HEW = os.path.join(ROOT, "interpreter", "hew.py")

# "  error: path:12: REFUTED body satisfies its contract in zero: q.n == old(q.n)"
ERROR = re.compile(r"^\s*error: (?P<path>[^:]+):(?P<line>\d+): (?P<msg>.*)$")


def classify(msg):
    """REFUTED, UNKNOWN, UNMODELLED or static — the kind of refusal."""
    for kind in ("REFUTED", "UNKNOWN", "UNMODELLED"):
        if msg.startswith(kind):
            return kind
    return "static"


def relative(path):
    """Inside the repo, name it from the root; outside, leave it alone.

    A scratch file in /tmp named by its distance from the repo is no
    clearer for the climb, and the pairs are grouped on this.
    """
    full = os.path.abspath(path)
    if full.startswith(ROOT + os.sep):
        return os.path.relpath(full, ROOT)
    return full


def parse(out):
    """The verdict and the obligations that failed, from check's output."""
    failures, lines = [], out.splitlines()
    for i, line in enumerate(lines):
        m = ERROR.match(line)
        if not m:
            continue
        msg = m.group("msg")
        # a wrapped message continues on indented lines that are not errors
        for cont in lines[i + 1:]:
            if ERROR.match(cont) or not cont.startswith("        "):
                break
            msg += " " + cont.strip()
        failures.append({
            "kind": classify(m.group("msg")),
            "line": int(m.group("line")),
            "message": msg,
        })

    if re.search(r"^\s*proved\s*$", out, re.M):
        verdict = "proved"
    elif re.search(r"^\s*not proved\s*$", out, re.M):
        verdict = "not proved"
    else:
        verdict = "error"
    return verdict, failures


def main(argv):
    if len(argv) < 3:
        print(__doc__.strip(), file=sys.stderr)
        return 2

    path = argv[2]
    try:
        with open(path) as f:
            source = f.read()
    except OSError:
        source = None

    started = time.time()
    r = subprocess.run([sys.executable, HEW] + argv[1:],
                       capture_output=True, text=True)
    elapsed = time.time() - started

    # pass the tool's own output through before anything else can fail
    sys.stdout.write(r.stdout)
    sys.stderr.write(r.stderr)

    if argv[1] == "check" and source is not None:
        verdict, failures = parse(r.stdout + r.stderr)
        record = {
            "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(started)),
            "seconds": round(elapsed, 3),
            "path": relative(path),
            "sha": hashlib.sha256(source.encode()).hexdigest()[:16],
            "verdict": verdict,
            "failures": failures,
            "source": source,
        }
        trace = os.environ.get("HEW_TRACE") or os.path.join(ROOT, ".hew-trace.jsonl")
        try:
            with open(trace, "a") as f:
                f.write(json.dumps(record) + "\n")
        except OSError as e:
            # never let recording break the thing being recorded
            print(f"trace: could not write {trace}: {e}", file=sys.stderr)

    return r.returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv))
