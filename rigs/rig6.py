#!/usr/bin/env python3
"""
Rig 6 -- can channel levels be inferred, and is inference local?

A block site generates constraints lvl(held) > lvl(blocked_on).
Question 1: does a consistent assignment always exist? (= acyclicity)
Question 2: do locally-satisfiable functions compose, or does composition
            create cycles invisible to each function alone?
Question 3: recursion -- a function calling itself on the same protocol.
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

def assignable(edges, n=6):
    """PROVED = NO assignment exists (constraints are cyclic).
       REFUTED = an assignment exists, and the model is one."""
    def b(z3):
        L = [z3.Int(f'l{i}') for i in range(n)]
        cons = z3.And([L[a] > L[b_] for a, b_ in edges])
        return z3.Not(cons), []
    return b

# f alone: holds 0, blocks on 1   -> l0 > l1
F = [(0, 1)]
# g alone: holds 1, blocks on 2   -> l1 > l2
G = [(1, 2)]
# h alone: holds 2, blocks on 0   -> l2 > l0
H = [(2, 0)]

def recursive(offset_allowed):
    """A function that blocks on the SAME channel it recurses through.
       offset_allowed: model levels as base + k, letting recursion step down."""
    def b(z3):
        if not offset_allowed:
            l = z3.Int('l')
            return z3.Not(l > l), []            # PROVED: self-loop unsatisfiable
        base, k = z3.Ints('base k')
        # each recursive step uses a strictly lower level; terminates at depth d
        d = z3.Int('d')
        cons = z3.And(d > 0, k > 0, base - k * d >= 0)
        return z3.Not(cons), []                 # REFUTED = assignment exists
    return b

TESTS = [
    ("chain f;g satisfiable",              assignable(F + G),         "REFUTED"),
    ("f;g;h forms a cycle",                assignable(F + G + H),     "PROVED"),
    ("f alone satisfiable",                assignable(F),             "REFUTED"),
    ("g alone satisfiable",                assignable(G),             "REFUTED"),
    ("h alone satisfiable",                assignable(H),             "REFUTED"),
    ("recursion, fixed level",             recursive(False),          "PROVED"),
    ("recursion, level parameter + depth", recursive(True),           "REFUTED"),
]

if __name__ == "__main__":
    print(f"{'claim':<38}{'got':<9}{'exp':<9}{'ok':<4}{'cost':>9}  stable")
    print("-" * 78)
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=200)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<38}{raw}"); continue
        ok = "yes" if d["v"] == expect else "NO"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<38}{d['v']:<9}{expect:<9}{ok:<4}{cost:>9}  {'yes' if d['stable'] else 'NO'}")
