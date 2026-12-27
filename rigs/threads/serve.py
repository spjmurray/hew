"""Build serve.c and server.c. SANITIZER is what gcc's -fsanitize takes.

    .venv/bin/python rigs/threads/serve.py DIR [SANITIZER]
    HEW_MEMORY_MB=100 DIR/serve 2 0 6 0 0 10
    HEW_MEMORY_MB=200 DIR/server 400 200 3 1000 10 1 0 40 2000 DIR/audit
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "interpreter"))
import hewc                                                      # noqa: E402

out = sys.argv[1]
c = hewc.compile_c(os.path.join(HERE, "serve.hew"), "go", every=True)
if hewc.DEEP not in c:
    c = c.replace(hewc.RUNTIME, hewc.RUNTIME + hewc.DEEP)
with open(os.path.join(out, "serve_hew.c"), "w") as f:
    f.write(c)
names = [f"-D{n.upper()}=" + re.search(rf"\b(f\d+_{n})\(", c)[1]
         for n in ("grow", "spin")]
san = sys.argv[2:]
flags = ["-O1", "-g", "-fsanitize=" + san[0]] if san else ["-O2"]
for name in ("serve", "server"):
    subprocess.run(["gcc", *flags, "-w", "-std=gnu11", "-D_GNU_SOURCE",
                    "-DHEW_TASKS", *names, "-pthread", "-I", out,
                    os.path.join(HERE, name + ".c"), "-lm", "-o",
                    os.path.join(out, name)], check=True)
