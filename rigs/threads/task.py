"""Build task.c, twice: to run, and with the address and thread sanitizers.

    .venv/bin/python rigs/threads/task.py DIR; DIR/task 4 300
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..")
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
import hewc                                                      # noqa: E402

out = sys.argv[1]
tests = open(os.path.join(ROOT, "tests", "run_tests.py")).read()
room = re.search(r'^ROOM = """\n(.*?)^"""', tests, re.M | re.S)[1]
# `go` as the test has it always asks. This one does not.
room = room.replace("if make_room(xs, 1) {", "if len(xs) < 4294967295 {")
with open(os.path.join(out, "room.hew"), "w") as f:
    f.write(room)
c = hewc.compile_c(os.path.join(out, "room.hew"), "go")


def put(old, new):
    global c
    assert c.count(old) == 1, old
    c = c.replace(old, new)


put("static char *hew_at, *hew_end;", "static __thread char *hew_at, *hew_end;")
put("static struct hew_spare { struct hew_spare *next; }\n    *hew_first[256], **hew_spares = hew_first;",
    "struct hew_spare { struct hew_spare *next; };\n"
    "static __thread struct hew_spare *hew_first[256], **hew_spares;")
put("static struct hew_job { hew_do *f; void *a; const void *b; } *hew_jobs;",
    "struct hew_job { hew_do *f; void *a; const void *b; };\n"
    "static __thread struct hew_job *hew_jobs;")
put("static size_t hew_njobs, hew_maxjobs;",
    "static __thread size_t hew_njobs, hew_maxjobs;")
put("static intptr_t hew_floor;", "static __thread intptr_t hew_floor;")
put('    fprintf(stderr, "runtime error: %s\\n", why);\n    exit(1);',
    "    hew_end_task(why);")
go = re.search(r"\b(f\d+_go)\(", c)[1]
with open(os.path.join(out, "room_task.c"), "w") as f:
    f.write(c)
for name, flags in (("task", ["-O3", "-march=native"]),
                    ("task_asan", ["-O1", "-g", "-fsanitize=address,undefined"]),
                    ("task_tsan", ["-O1", "-g", "-fsanitize=thread"])):
    subprocess.run(["gcc", *flags, "-w", "-std=gnu11", "-D_GNU_SOURCE",
                    "-DHEW_ARENA", "-DGO=" + go, "-pthread", "-I", out,
                    os.path.join(HERE, "task.c"), "-o", os.path.join(out, name)],
                   check=True)
