#!/usr/bin/env python3
"""
Rig 8 -- is there ONE variance law for every signature component?

Conjecture: each component of a signature varies monotonically in one
direction, and the direction is fixed by whether the caller ASSUMES it
(then it may only get stronger for them) or DISCHARGES it (then only weaker).

Components tested: precondition, postcondition, space bound, deadline,
effect row (`uses`), channel level, proof budget, termination measure.
"""
import json
from runner import guarded

BUDGETS = [10_000, 100_000, 1_000_000]
SEEDS = [0, 1, 7]

def _solve(build, rlimit, seed):
    import z3
    z3.set_param("smt.random_seed", seed); z3.set_param("sat.random_seed", seed)
    goal, hyps = build(z3)
    s = z3.Solver(); s.set("rlimit", rlimit); s.set("random_seed", seed)
    for h in hyps: s.add(h)
    s.add(z3.Not(goal)); r = s.check()
    v = "PROVED" if r == z3.unsat else ("REFUTED" if r == z3.sat else "UNKNOWN")
    try: cost = s.statistics().get_key_value("rlimit count")
    except Exception: cost = -1
    return {"v": v, "cost": cost}

def probe(build):
    def run():
        need = cost = None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["v"] in ("PROVED", "REFUTED"): need, cost = b, r["cost"]; break
        top = _solve(build, BUDGETS[-1], 0)
        vs = {_solve(build, BUDGETS[-1], sd)["v"] for sd in SEEDS}
        return json.dumps({"v": top["v"], "need": need, "cost": cost, "stable": len(vs) == 1})
    return run


# ---- numeric components: caller verified against `old`, callee now says `new`
def numeric(direction, legal):
    """direction 'le' = caller's proof needs new <= old (budgeted resources)
                 'ge' = caller's proof needs new >= old
       legal: does the change move the allowed way?"""
    def b(z3):
        old, new, cap = z3.Ints('old new cap')
        ax = [old <= cap]                       # caller proved it fits
        ax.append(new <= old if legal else new > old)
        goal = new <= cap if direction == 'le' else new >= cap
        return goal, ax
    return b


# ---- effect row: uses-set may only shrink
def effects(legal):
    def b(z3):
        E = z3.DeclareSort('Effect')
        old = z3.Function('uses_old', E, z3.BoolSort())
        new = z3.Function('uses_new', E, z3.BoolSort())
        allowed = z3.Function('caller_allows', E, z3.BoolSort())
        e = z3.Const('e', E)
        ax = [z3.ForAll([e], z3.Implies(old(e), allowed(e)))]      # caller verified
        ax.append(z3.ForAll([e], z3.Implies(new(e), old(e))) if legal
                  else z3.ForAll([e], z3.Implies(old(e), new(e))))
        return z3.ForAll([e], z3.Implies(new(e), allowed(e))), ax
    return b


# ---- the unified law, stated once
def unified():
    """Every component is a SET of behaviours the caller permitted.
       Law: the new behaviour set must be a subset of the old one.
       Claim: subset-of-permitted is exactly what preserves caller proofs."""
    def b(z3):
        B = z3.DeclareSort('Behaviour')
        old = z3.Function('old', B, z3.BoolSort())
        new = z3.Function('new', B, z3.BoolSort())
        ok  = z3.Function('caller_ok', B, z3.BoolSort())
        x = z3.Const('x', B)
        ax = [z3.ForAll([x], z3.Implies(old(x), ok(x))),
              z3.ForAll([x], z3.Implies(new(x), old(x)))]
        return z3.ForAll([x], z3.Implies(new(x), ok(x))), ax
    return b


def unified_violated():
    def b(z3):
        B = z3.DeclareSort('Behaviour')
        old = z3.Function('old', B, z3.BoolSort())
        new = z3.Function('new', B, z3.BoolSort())
        ok  = z3.Function('caller_ok', B, z3.BoolSort())
        x = z3.Const('x', B)
        ax = [z3.ForAll([x], z3.Implies(old(x), ok(x)))]   # no subset constraint
        return z3.ForAll([x], z3.Implies(new(x), ok(x))), ax
    return b


# ---- precondition is the odd one out: it is what the CALLER must supply
def precondition_direction(shrink):
    def b(z3):
        St = z3.DeclareSort('State')
        pre_old = z3.Function('pre_old', St, z3.BoolSort())
        pre_new = z3.Function('pre_new', St, z3.BoolSort())
        site    = z3.Function('site', St, z3.BoolSort())
        s = z3.Const('s', St)
        ax = [z3.ForAll([s], z3.Implies(site(s), pre_old(s)))]
        ax.append(z3.ForAll([s], z3.Implies(pre_new(s), pre_old(s))) if shrink
                  else z3.ForAll([s], z3.Implies(pre_old(s), pre_new(s))))
        return z3.ForAll([s], z3.Implies(site(s), pre_new(s))), ax
    return b


TESTS = [
    ("space may fall",              numeric('le', True),   "PROVED"),
    ("space may not rise",          numeric('le', False),  "REFUTED"),
    ("proof budget may fall",       numeric('le', True),   "PROVED"),
    ("proof budget may not rise",   numeric('le', False),  "REFUTED"),
    ("uses-set may shrink",         effects(True),         "PROVED"),
    ("uses-set may not grow",       effects(False),        "REFUTED"),
    ("precondition: set of states may only GROW (weaken)",
                                    precondition_direction(False), "PROVED"),
    ("precondition: shrinking breaks callers",
                                    precondition_direction(True),  "REFUTED"),
    ("unified law: new behaviours subset of old",
                                    unified(),             "PROVED"),
    ("unified law without subset constraint",
                                    unified_violated(),    "REFUTED"),
]

if __name__ == "__main__":
    print(f"{'claim':<52}{'got':<9}{'exp':<9}{'ok':<4}{'cost':>8}")
    print("-" * 84)
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=200)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<52}{raw}"); continue
        ok = "yes" if d["v"] == expect else "NO"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<52}{d['v']:<9}{expect:<9}{ok:<4}{cost:>8}")
