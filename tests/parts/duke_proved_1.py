"""Duke Nukem 3D: the game's files are proved (1 of 2)."""
import os

from common import DUKE, case, deep_stack
from duke_proofs import PROVED, proved
import hewc

deep_stack()          # as it was when these ran after recurse.hew
for _main in ("duke", "worldcheck", "menucheck", "tallycheck", "filmcheck", "tapecheck", "wordcheck", "reelcheck"):
    _gd, _gc = hewc.program(os.path.join(DUKE, _main + ".hew"))
    case(f"duke: `{_main}` is well formed", not _gc.errors, f"{_gc.errors[:1]}")
proved(PROVED[0::2])
