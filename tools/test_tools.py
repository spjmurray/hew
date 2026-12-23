#!/usr/bin/env python3
"""Tests for the trace and the pairing. Run it from the repo root.

    python3 tools/test_tools.py

The end-to-end case proves a real pair is captured: a loop whose body
writes one field of a record and so forgets another, refuted, then the
invariant that pins it, proved. The rest are the cases that must NOT
make a pair, because a recorder that pairs everything is worth nothing.
"""

import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))

import pairs as P                                              # noqa: E402
import trace as T                                              # noqa: E402

REFUTED = """type Cell = { v: u32 }
type Q = { cells: list<Cell>, n: u32 } where this.n <= len(this.cells)
fn zero(q: &mut Q) -> bool
    ensures  q.n == old(q.n)
    uses     { clock.deadline }
{
    let i = 0;
    while i < q.n
        invariant i <= q.n
        decreases q.n - i
    {
        q.cells[i].v = 0;
        i = i + 1
    };
    true
}
"""
PROVED = REFUTED.replace("        invariant i <= q.n\n",
                         "        invariant i <= q.n,\n                  q.n == old(q.n)\n")

ok = 0
bad = []


def check(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        bad.append(name)


def record(path, sha, verdict, failures, source="x", seconds=0.1):
    return {"at": "now", "seconds": seconds, "path": path, "sha": sha,
            "verdict": verdict, "failures": failures, "source": source}


def refusal(kind, message, line=1):
    return {"kind": kind, "line": line, "message": message}


# ── the output parser ────────────────────────────────────────────────

verdict, failures = T.parse(
    "f.hew: 3 declarations, 0 static errors\n"
    "  error: f.hew:3: REFUTED body satisfies its contract in zero: q.n == old(q.n)\n"
    "  not proved\n")
check("parse: a refutation is read", verdict == "not proved" and len(failures) == 1)
check("parse: a refutation is classified", failures[0]["kind"] == "REFUTED")
check("parse: the obligation survives", "q.n == old(q.n)" in failures[0]["message"])

verdict, failures = T.parse("f.hew: 1 declarations, 0 static errors\n  proved\n")
check("parse: proved is read", verdict == "proved" and failures == [])

verdict, failures = T.parse(
    "f.hew: 1 declarations, 1 static errors\n"
    "  error: f.hew:1: field T.m: no such type 'map'\n")
check("parse: a static error is not a refutation",
      failures and failures[0]["kind"] == "static")

# a wrapped message is one obligation, not one per line
verdict, failures = T.parse(
    "  error: f.hew:3: drain can reach a back-edge — a loop, a recursive call,\n"
    "        but does not declare `uses { clock.deadline }`. What can interrupt\n"
    "  not proved\n")
check("parse: a wrapped message stays one obligation", len(failures) == 1)
check("parse: the wrapped tail is kept",
      "clock.deadline" in failures[0]["message"])

# ── what must not be paired ──────────────────────────────────────────

one = refusal("REFUTED", "a")
check("pairs: an unchanged file is not a pair", list(P.pairs([
    record("f", "aaaa", "not proved", [one]),
    record("f", "aaaa", "not proved", [one]),
])) == [])

check("pairs: an edit that clears nothing is not a pair", list(P.pairs([
    record("f", "aaaa", "not proved", [one]),
    record("f", "bbbb", "not proved", [one]),
])) == [])

check("pairs: going backwards is not a pair", list(P.pairs([
    record("f", "aaaa", "not proved", [one]),
    record("f", "bbbb", "not proved", [one, refusal("REFUTED", "b")]),
])) == [])

check("pairs: two files do not pair with each other", list(P.pairs([
    record("f", "aaaa", "not proved", [one]),
    record("g", "bbbb", "proved", []),
])) == [])

# ── what must be paired ──────────────────────────────────────────────

got = list(P.pairs([
    record("f", "aaaa", "not proved", [one, refusal("REFUTED", "b")]),
    record("f", "bbbb", "not proved", [refusal("REFUTED", "b")]),
]))
check("pairs: clearing one of two is a pair", len(got) == 1)
check("pairs: only the cleared one is named",
      got and [c["message"] for c in got[0]["cleared"]] == ["a"])
check("pairs: what is still failing is kept",
      got and [c["message"] for c in got[0]["still_failing"]] == ["b"])

# an obligation that only moved line is the same obligation
check("pairs: a moved obligation is not cleared", list(P.pairs([
    record("f", "aaaa", "not proved", [refusal("REFUTED", "a", line=3)]),
    record("f", "bbbb", "not proved", [refusal("REFUTED", "a", line=9)]),
])) == [])

# ── end to end, against the real prover ──────────────────────────────

with tempfile.TemporaryDirectory() as d:
    hew, trace = os.path.join(d, "zero.hew"), os.path.join(d, "trace.jsonl")
    env = dict(os.environ, HEW_TRACE=trace)

    for source in (REFUTED, PROVED):
        with open(hew, "w") as f:
            f.write(source)
        subprocess.run([sys.executable, os.path.join(ROOT, "tools", "trace.py"),
                        "check", hew], capture_output=True, text=True, env=env)

    with open(trace) as f:
        records = [json.loads(line) for line in f if line.strip()]

    check("end to end: both checks recorded", len(records) == 2)
    check("end to end: the first was refused",
          records and records[0]["verdict"] == "not proved")
    check("end to end: the second proved",
          len(records) > 1 and records[1]["verdict"] == "proved")

    found = list(P.pairs(records))
    check("end to end: one pair", len(found) == 1)
    check("end to end: it reached proved",
          found and found[0]["reached"] == "proved")
    check("end to end: the invariant is the fix",
          found and "+                  q.n == old(q.n)" in found[0]["diff"])
    check("end to end: the source is kept verbatim",
          found and found[0]["before"] == REFUTED and found[0]["after"] == PROVED)

    # the tool passes its subject's output and status through untouched
    with open(hew, "w") as f:
        f.write("type Bad = { m: map<u32, u32> }\n")
    direct = subprocess.run([sys.executable, os.path.join(ROOT, "interpreter", "hew.py"),
                             "check", hew], capture_output=True, text=True)
    through = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "trace.py"),
                              "check", hew], capture_output=True, text=True, env=env)
    check("end to end: output passes through unchanged",
          direct.stdout == through.stdout)
    check("end to end: exit status passes through unchanged",
          direct.returncode == through.returncode)

print(f"{ok}/{ok + len(bad)} passed")
for name in bad:
    print(f"  FAILED {name}")
sys.exit(1 if bad else 0)
