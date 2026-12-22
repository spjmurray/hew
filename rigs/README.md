# Z3 rigs

`pip install z3-solver`, then run any rig from this directory. Each prints its
claims, the verdict, the expected verdict and the solver step cost; the last
line reports mismatches.

All run under a deterministic harness (`runner.py`): step-count bounds rather
than wall clock, pinned seeds, each attempt sandboxed.

**Discount these.** Every model was written and marked by the same author, and
models that disagreed with predictions were revised until they agreed. Several
results (the variance law, contract substitution) are known theory with step
counts attached. They are evidence of internal consistency, not correctness.
See `docs/DESIGN.md` §13 for what each one decided.

`rig11.py` is the newest: measure variance under revision. It carries its
own stated blind spot (case F — the encoding tests cycle freedom and is
insensitive to well-foundedness, so it cannot be cited for the `m >= 0`
rule) and a corrected control (case C — the first version put two program
versions in one state space and proved for the wrong reason). Both are left
in the file rather than tidied away.
