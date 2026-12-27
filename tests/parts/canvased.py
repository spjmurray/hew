"""The screen: `tests/canvased.py`, which also runs by itself for longer."""
from common import case, deep_stack, have_z3
import canvased

deep_stack()
if have_z3():
    canvased.check(case)
