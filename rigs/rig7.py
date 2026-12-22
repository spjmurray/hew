#!/usr/bin/env python3
"""
Rig 7 -- contract variance, and whether it interacts with channel levels.

Claim A (soundness of substitution): if a callee's precondition only WEAKENS
and its postcondition only STRENGTHENS, every existing caller's proof survives.

Claim B (the anti-hack property): narrowing a precondition -- the classic way
to dodge an awkward case -- must break callers IMMEDIATELY, not silently.

Claim C: does a contract change that shifts a channel's level constraints
break a caller's deadlock proof? (two mechanisms, modelled together)
"""
import json
from runner import guarded

BUDGETS = [10_000, 100_000, 1_000_000, 10_000_000]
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


def S(z3):
    """State sort, with old/new pre- and postconditions as predicates."""
    St = z3.DeclareSort('State')
    pre_old  = z3.Function('pre_old',  St, z3.BoolSort())
    pre_new  = z3.Function('pre_new',  St, z3.BoolSort())
    post_old = z3.Function('post_old', St, St, z3.BoolSort())
    post_new = z3.Function('post_new', St, St, z3.BoolSort())
    # what the caller assumed at its call site, and what it must establish
    site_pre = z3.Function('site_pre',  St, z3.BoolSort())
    need     = z3.Function('caller_needs', St, St, z3.BoolSort())
    return St, pre_old, pre_new, post_old, post_new, site_pre, need


def caller_proof(variance):
    """variance: 'legal'   pre weakens, post strengthens
                 'narrow'  pre strengthens (the hack)
                 'weakpost' post weakens
       Goal: the caller's obligation still discharges under the NEW contract."""
    def b(z3):
        St, pre_old, pre_new, post_old, post_new, site_pre, need = S(z3)
        s0, s1 = z3.Consts('s0 s1', St)
        ax = [
            # the caller verified against the OLD contract
            z3.ForAll([s0], z3.Implies(site_pre(s0), pre_old(s0))),
            z3.ForAll([s0, s1], z3.Implies(post_old(s0, s1), need(s0, s1))),
        ]
        if variance == "legal":
            ax += [z3.ForAll([s0], z3.Implies(pre_old(s0), pre_new(s0))),          # weaken
                   z3.ForAll([s0, s1], z3.Implies(post_new(s0, s1), post_old(s0, s1)))]  # strengthen
        elif variance == "narrow":
            ax += [z3.ForAll([s0], z3.Implies(pre_new(s0), pre_old(s0))),          # STRENGTHEN pre
                   z3.ForAll([s0, s1], z3.Implies(post_new(s0, s1), post_old(s0, s1)))]
        elif variance == "weakpost":
            ax += [z3.ForAll([s0], z3.Implies(pre_old(s0), pre_new(s0))),
                   z3.ForAll([s0, s1], z3.Implies(post_old(s0, s1), post_new(s0, s1)))]  # WEAKEN post
        goal = z3.ForAll([s0, s1],
                 z3.And(z3.Implies(site_pre(s0), pre_new(s0)),
                        z3.Implies(post_new(s0, s1), need(s0, s1))))
        return goal, ax
    return b


def hack_detectable():
    """Is an illegal narrowing mechanically detectable from the two contracts
       alone, without looking at callers?"""
    def b(z3):
        St, pre_old, pre_new, *_ = S(z3)
        s0 = z3.Const('s0', St)
        weakens = z3.ForAll([s0], z3.Implies(pre_old(s0), pre_new(s0)))
        # claim: if it does NOT weaken, there is a witness state
        return z3.Implies(z3.Not(weakens),
                          z3.Exists([s0], z3.And(pre_old(s0), z3.Not(pre_new(s0))))), []
    return b


def level_variance(kind):
    """kind: 'same'    contract change leaves the level constraint as-is
             'raise'   callee now blocks on a HIGHER level than before
       Goal: caller's deadlock proof (strict drop) still holds."""
    def b(z3):
        lc_held, lc_block_old, lc_block_new = z3.Ints('held blocked_old blocked_new')
        ax = [lc_held > lc_block_old]              # caller verified this
        if kind == "same":
            ax.append(lc_block_new == lc_block_old)
        else:
            ax.append(lc_block_new > lc_block_old)  # callee now blocks higher
        return lc_held > lc_block_new, ax
    return b


TESTS = [
    ("legal variance: caller survives",     caller_proof("legal"),    "PROVED"),
    ("narrowed precondition: caller breaks", caller_proof("narrow"),  "REFUTED"),
    ("weakened postcondition: breaks",      caller_proof("weakpost"), "REFUTED"),
    ("narrowing detectable from contracts", hack_detectable(),        "PROVED"),
    ("level unchanged: deadlock proof ok",  level_variance("same"),   "PROVED"),
    ("level raised: deadlock proof ok?",    level_variance("raise"),  "REFUTED"),
]

if __name__ == "__main__":
    print(f"{'claim':<40}{'got':<9}{'exp':<9}{'ok':<4}{'cost':>9}  stable")
    print("-" * 80)
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=300)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<40}{raw}"); continue
        ok = "yes" if d["v"] == expect else "NO"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<40}{d['v']:<9}{expect:<9}{ok:<4}{cost:>9}  {'yes' if d['stable'] else 'NO'}")
