"""Reading files, inflate and zip: `tests/zipped.py`, which also runs by itself for longer."""
from common import case, deep_stack, have_z3
import zipped

deep_stack()
if have_z3():
    zipped.check(case)
