"""Does the SAT solver live through being refused memory?

    python3 rigs/memory/survive.py DIR CLAUSES

Writes skip.hew and forget.hew to DIR, which stand for memory running out by
refusing to hold more than CLAUSES clauses. One goes on without the new clause.
The other goes back to the start and forgets old ones. Both prove. Build them
with hewc and run them with HEW_DEADLINE_MS set, since one does not end.
"""
import os
import shutil
import sys

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..",
                    "benchmarks", "satlib")
out, most = sys.argv[1], int(sys.argv[2])
src = open(os.path.join(HERE, "satlib.hew")).read()
LEARN = "                        learn(s, p, l);\n"
assert src.count(LEARN) == 1
for name, instead in {"skip": "s.bad = s.bad",
                      "forget": "backjump(s, 0); reduce(s, p); s.bad = s.bad"
                      }.items():
    with open(os.path.join(out, name + ".hew"), "w") as f:
        f.write(src.replace(LEARN, f"""\
                        if len(s.cs) < {most} {{
                            learn(s, p, l);
                            s.bad = s.bad
                        }} else {{
                            {instead}
                        }};
"""))
shutil.copy(os.path.join(HERE, "lrat.hew"), out)
