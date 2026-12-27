"""Sine, cosine and the rest: `tests/elementary.py`, which also runs by itself for longer."""
from common import case, deep_stack, have_z3
import elementary

deep_stack()
if have_z3():
    elementary.check(case)
