"""Duke Nukem 3D: a check taken out is missed (3 of 3)."""
from common import deep_stack
from duke_proofs import BROKEN, refuted

deep_stack()          # as it was when these ran after recurse.hew
refuted(BROKEN[2::3])
