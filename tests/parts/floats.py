"""Floats: `tests/floats.py`, which also runs by itself for longer."""
from common import case, deep_stack, have_z3
import floats

deep_stack()
if have_z3():
    floats.check(case)
