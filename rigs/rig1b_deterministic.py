#!/usr/bin/env python3
"""
Deterministic harness: rlimit (step count) instead of wall clock, seeds pinned,
solver version recorded, every query hashed. Same input -> same verdict, any box.

Measures, per obligation:
  cost      rlimit actually consumed when it closed
  need      smallest rlimit budget at which it closes
  stable?   identical verdict across seeds and repeats
"""
import hashlib, json
from runner import guarded

SEEDS = [0, 1, 7, 42]
BUDGETS = [1_000, 10_000, 100_000, 1_000_000, 10_000_000]


def _solve(build, rlimit, seed, want_smt=False):
    import z3
    z3.set_param("smt.random_seed", seed)
    z3.set_param("sat.random_seed", seed)
    goal, hyps = build(z3)
    s = z3.Solver()
    s.set("rlimit", rlimit)
    s.set("random_seed", seed)
    for h in hyps:
        s.add(h)
    s.add(z3.Not(goal))
    smt = s.to_smt2() if want_smt else ""
    r = s.check()
    verdict = "PROVED" if r == z3.unsat else ("REFUTED" if r == z3.sat else "UNKNOWN")
    try:
        cost = s.statistics().get_key_value("rlimit count")
    except Exception:
        cost = -1
    return {"verdict": verdict, "cost": cost, "z3": z3.get_version_string(),
            "smt_sha": hashlib.sha256(smt.encode()).hexdigest()[:12] if want_smt else None}


def probe(build):
    """Budget sweep + seed/repeat stability, all deterministic."""
    def run():
        out = {}
        # smallest budget that closes it
        need, cost = None, None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["verdict"] == "PROVED":
                need, cost = b, r["cost"]
                break
        top = _solve(build, BUDGETS[-1], 0, want_smt=True)
        out.update(verdict=top["verdict"], need=need, cost=cost,
                   z3=top["z3"], sha=top["smt_sha"])
        # stability across seeds and repeats at the top budget
        vs = set()
        for sd in SEEDS:
            for _ in range(2):
                vs.add(_solve(build, BUDGETS[-1], sd)["verdict"])
        out["stable"] = (len(vs) == 1)
        out["seen"] = sorted(vs)
        return json.dumps(out)
    return run


# ---- obligations under test -------------------------------------------------
def scratch_axiom(goal):
    """Scratch-region rule, explicit unfolding axioms (the encoding that works)."""
    def b(z3):
        s = z3.Int('s'); n = z3.Int('n'); k = z3.Int('k')
        p = z3.Function('p', z3.IntSort(), z3.IntSort())
        ax = [s > 0, p(0) == 0,
              z3.ForAll([n], z3.Implies(n > 0, p(n) == z3.If(p(n-1) >= s, p(n-1), s)))]
        g = {"base": p(1) == s,
             "step": z3.Implies(z3.And(k >= 1, p(k) == s), p(k+1) == s),
             "unfold100": p(100) == s}[goal]
        return g, ax
    return b


def scratch_recfun():
    """Same maths, Z3's recursive-function support. Expected structurally stuck."""
    def b(z3):
        s = z3.Int('s'); n = z3.Int('n')
        p = z3.RecFunction('p', z3.IntSort(), z3.IntSort())
        z3.RecAddDefinition(p, [n], z3.If(n <= 0, 0, z3.If(p(n-1) >= s, p(n-1), s)))
        return p(1) >= 0, [s > 0]
    return b


def retain_step():
    def b(z3):
        s = z3.Int('s'); r = z3.Int('r'); k = z3.Int('k'); n = z3.Int('n')
        peak = z3.Function('peak', z3.IntSort(), z3.IntSort())
        ret = z3.Function('ret', z3.IntSort(), z3.IntSort())
        ax = [s > 0, r > 0, peak(0) == 0, ret(0) == 0,
              z3.ForAll([n], z3.Implies(n > 0, ret(n) == ret(n-1) + r)),
              z3.ForAll([n], z3.Implies(n > 0, peak(n) ==
                        z3.If(peak(n-1) >= ret(n-1) + s, peak(n-1), ret(n-1) + s)))]
        g = z3.Implies(z3.And(k >= 0, peak(k) <= r*k + s, ret(k) == r*k),
                       peak(k+1) <= r*(k+1) + s)
        return g, ax
    return b


def dq_strong_induction():
    def b(z3):
        r = z3.Int('r'); n = z3.Int('n'); k = z3.Int('k'); m = z3.Int('m')
        p = z3.Function('p', z3.IntSort(), z3.IntSort())
        ax = [r > 0,
              z3.ForAll([n], z3.Implies(n <= 1, p(n) == 0)),
              z3.ForAll([n], z3.Implies(n > 1, p(n) == r*(n/2) + p(n/2)))]
        g = z3.Implies(z3.And(k >= 2,
                              z3.ForAll([m], z3.Implies(z3.And(m >= 1, m < k), p(m) <= r*m))),
                       p(k) <= r*k)
        return g, ax
    return b


def admission():
    def b(z3):
        s, r, n, B, used = z3.Ints('s r n B used')
        return (z3.Implies(r*n + s <= B - used, used + r*n + s <= B),
                [s > 0, r > 0, B > 0, used >= 0, used <= B, n >= 0])
    return b


TESTS = [
    ("scratch rule, base",            scratch_axiom("base")),
    ("scratch rule, induction step",  scratch_axiom("step")),
    ("scratch rule, concrete n=100",  scratch_axiom("unfold100")),
    ("scratch rule via RecFunction",  scratch_recfun()),
    ("retaining loop, step",          retain_step()),
    ("divide & conquer, strong step", dq_strong_induction()),
    ("admission control",             admission()),
]

if __name__ == "__main__":
    print(f"{'obligation':<32} {'verdict':<8} {'need':>10} {'cost':>9}  stable  sha")
    print("-" * 82)
    for name, build in TESTS:
        res = guarded(probe(build), secs=180)
        try:
            d = json.loads(res)
        except Exception:
            print(f"{name:<32} {res}")
            continue
        need = f"{d['need']:,}" if d['need'] else "-"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<32} {d['verdict']:<8} {need:>10} {cost:>9}  "
              f"{'yes' if d['stable'] else 'NO ' + str(d['seen'])}    {d['sha']}")
