"""What it costs the SAT solver to be able to drop a learnt clause.

    python3 interpreter/hewc.py benchmarks/satlib/satlib.hew main DIR/sat.c
    python3 rigs/memory/drop.py DIR

Writes base.c, budget.c, ask.c and aside.c beside it, by editing text, so it
breaks when hewc's output changes. Build each with the flags hewc uses. Nothing
runs out: this is the cost of being ready to.
"""
import re
import sys

D = sys.argv[1]
s = open(f"{D}/sat.c").read()
call = re.search(r"\n *(\w+ = f\d+_learn\(.*\);)\n", s)[1]
lst = re.search(r"(L\d+) m_cs;", s)[1]
i = s.index("typedef struct")
HEAD = """#include <setjmp.h>
static jmp_buf *hew_edge;
static unsigned long hew_limit = 1ul << 40, learns, fired;
static volatile unsigned long hew_used;
static void st(void) { fprintf(stderr, "learns %lu fired %lu\\n", learns, fired); }
"""
MAIN = "int main(int argc, char **argv) {"
for name, new in {
    "base": call,
    # a budget about the step: somewhere to come back to, and a tighter limit
    "budget": "{ jmp_buf e, *was = hew_edge; unsigned long lim = hew_limit; "
              "hew_edge = &e; if (hew_limit > hew_used + 1000000) "
              "hew_limit = hew_used + 1000000; if (!_setjmp(e)) { " + call +
              " } else fired++; hew_edge = was; hew_limit = lim; }",
    # ask what is left, and do not begin
    "ask": f"if (hew_limit - hew_used > 4096) {{ {call} }} else fired++;",
    # the clauses copied first, so that the step writes nothing it cannot undo
    "aside": f"{{ static {lst} was; {lst}_copy(&was, &(*p_s).m_cs); "
             f'__asm__ volatile("" : : "r"(&was) : "memory"); {call} }}',
}.items():
    t = (s[:i] + HEAD + s[i:]).replace(call, "learns++; " + new)
    open(f"{D}/{name}.c", "w").write(t.replace(MAIN, MAIN + " atexit(st);", 1))
