#!/usr/bin/env python3
"""
Rig 9 -- the reviewer's #1: vacuity and obligation-pushing.

Claim under test: the checked set can be evaded without touching the trusted
set, by writing preconditions that make obligations disappear rather than
discharge them.

Four candidate checks, each modelled as an obligation the compiler would emit:

  V1 satisfiable    exists an input satisfying `requires`      (kills requires false)
  V2 reachable      each `ensures` holds on some real run      (kills ensures false)
  V3 load-bearing   the body fails to verify without the clause (kills padding)
  V4 non-escalating a caller can discharge the callee's `requires`
                    from its own, without inventing new state  (kills pushing)

Also measured: does the variance law already catch precondition strengthening
on REVISION (the reviewer says it does not; the design says it does), and does
it catch anything at all for a newly authored function (it should not).
"""
import json
from runner import guarded

BUDGETS = [10_000, 100_000, 1_000_000, 10_000_000]
SEEDS = [0, 1, 7]


def _solve(build, rlimit, seed):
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
    r = s.check()
    v = "PROVED" if r == z3.unsat else ("REFUTED" if r == z3.sat else "UNKNOWN")
    wit = ""
    if r == z3.sat:
        m = s.model()
        wit = "; ".join(f"{d.name()}={m[d]}" for d in m.decls())[:120]
    try:
        cost = s.statistics().get_key_value("rlimit count")
    except Exception:
        cost = -1
    return {"v": v, "cost": cost, "wit": wit}


def probe(build):
    def run():
        need = cost = None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["v"] in ("PROVED", "REFUTED"):
                need, cost = b, r["cost"]
                break
        top = _solve(build, BUDGETS[-1], 0)
        vs = {_solve(build, BUDGETS[-1], sd)["v"] for sd in SEEDS}
        return json.dumps({"v": top["v"], "need": need, "cost": cost,
                           "stable": len(vs) == 1, "wit": top["wit"]})
    return run


# ───────────────────────────────────────── V1: precondition satisfiability
# The check the compiler emits: exists an input satisfying `requires`.
# A PROVED verdict here means "the precondition is satisfiable" was
# established; REFUTED means the check correctly fails on requires false.

def v1(kind):
    def b(z3):
        St = z3.DeclareSort('State')
        pre = z3.Function('pre', St, z3.BoolSort())
        s = z3.Const('s', St)
        ax = []
        if kind == "false":
            ax.append(z3.ForAll([s], z3.Not(pre(s))))          # requires false
        elif kind == "real":
            w = z3.Const('w', St)
            ax.append(pre(w))                                   # some state satisfies it
        elif kind == "unsat_conjunction":
            n = z3.Int('n')
            pre2 = z3.Function('pre2', z3.IntSort(), z3.BoolSort())
            ax.append(z3.ForAll([n], pre2(n) == z3.And(n > 5, n < 3)))
            return z3.Exists([n], pre2(n)), ax                  # subtler vacuity
        return z3.Exists([s], pre(s)), ax
    return b


# ───────────────────────────────────────── V2: postcondition non-vacuity
def v2(kind):
    def b(z3):
        St = z3.DeclareSort('State')
        post = z3.Function('post', St, St, z3.BoolSort())
        reach = z3.Function('reachable', St, St, z3.BoolSort())
        a, c = z3.Consts('a c', St)
        ax = []
        if kind == "trivial":
            ax.append(z3.ForAll([a, c], post(a, c)))            # ensures true
        else:
            ax.append(z3.ForAll([a, c], z3.Implies(post(a, c), reach(a, c))))
            w1, w2, x1, x2 = z3.Consts('w1 w2 x1 x2', St)
            ax += [post(w1, w2), reach(w1, w2),
                   reach(x1, x2), z3.Not(post(x1, x2))]   # genuinely restrictive
        # the check: the postcondition excludes at least one reachable pair
        return z3.Exists([a, c], z3.And(reach(a, c), z3.Not(post(a, c)))), ax
    return b


# ───────────────────────────────────────── V3: is the clause load-bearing?
def v3(kind):
    """Body verifies WITHOUT the clause => the clause was padding."""
    def b(z3):
        St = z3.DeclareSort('State')
        pre = z3.Function('pre', St, z3.BoolSort())
        extra = z3.Function('extra', St, z3.BoolSort())
        ok = z3.Function('body_ok', St, z3.BoolSort())
        s = z3.Const('s', St)
        if kind == "padding":
            ax = [z3.ForAll([s], ok(s))]                        # verifies regardless
        else:
            w = z3.Const('w', St)
            ax = [z3.ForAll([s], ok(s) == z3.And(pre(s), extra(s))),
                  pre(w), z3.Not(extra(w))]               # clause actually bites
        # check emitted: does some state satisfy pre but NOT the body obligation
        # when `extra` is dropped? If not, `extra` bought nothing.
        return z3.Exists([s], z3.And(pre(s), z3.Not(ok(s)))), ax
    return b


# ───────────────────────────────────────── V4: obligation-pushing
# Caller f calls callee g. g's precondition is P. The question is whether f
# discharged P from its own precondition Q, or merely re-declared it.

def v4(kind):
    def b(z3):
        St = z3.DeclareSort('State')
        Q = z3.Function('caller_pre', St, z3.BoolSort())
        P = z3.Function('callee_pre', St, z3.BoolSort())
        s = z3.Const('s', St)
        ax = []
        if kind == "discharged":
            # caller establishes P from real work, not from assuming it
            body = z3.Function('after_body', St, St)
            ax.append(z3.ForAll([s], z3.Implies(Q(s), P(body(s)))))
            t = z3.Const('t', St)
            return z3.ForAll([s], z3.Implies(Q(s), z3.Exists([t], P(t)))), ax
        if kind == "pushed":
            # caller's precondition IS the callee's, verbatim: pure pass-through
            ax.append(z3.ForAll([s], Q(s) == P(s)))
            # check emitted: caller's pre strictly weaker than callee's?
            return z3.Exists([s], z3.And(Q(s), z3.Not(P(s)))), ax
        if kind == "pushed_chain":
            # three layers, each passing the same obligation up untouched
            R = z3.Function('outer_pre', St, z3.BoolSort())
            ax += [z3.ForAll([s], Q(s) == P(s)), z3.ForAll([s], R(s) == Q(s))]
            return z3.Exists([s], z3.And(R(s), z3.Not(P(s)))), ax
    return b


# ───────────────────────── does variance catch STRENGTHENING on revision?
def variance(kind):
    def b(z3):
        St = z3.DeclareSort('State')
        old = z3.Function('pre_old', St, z3.BoolSort())
        new = z3.Function('pre_new', St, z3.BoolSort())
        site = z3.Function('call_site', St, z3.BoolSort())
        s = z3.Const('s', St)
        ax = [z3.ForAll([s], z3.Implies(site(s), old(s)))]      # caller verified
        if kind == "strengthened":
            ax.append(z3.ForAll([s], z3.Implies(new(s), old(s))))
        else:
            ax.append(z3.ForAll([s], z3.Implies(old(s), new(s))))
        # caller's proof survives?
        return z3.ForAll([s], z3.Implies(site(s), new(s))), ax
    return b


def authored_fresh():
    """A brand new function: no previous version, so nothing constrains its
       precondition. Expect the check to find no violation -- the gap."""
    def b(z3):
        St = z3.DeclareSort('State')
        new = z3.Function('pre_new', St, z3.BoolSort())
        s = z3.Const('s', St)
        return z3.ForAll([s], new(s)), []
    return b


TESTS = [
    ("V1 requires false caught",        v1("false"),            "REFUTED"),
    ("V1 real precondition passes",     v1("real"),             "PROVED"),
    ("V1 unsat conjunction caught",     v1("unsat_conjunction"), "REFUTED"),
    ("V2 ensures true caught",          v2("trivial"),          "REFUTED"),
    ("V2 real postcondition passes",    v2("real"),             "PROVED"),
    ("V3 padding clause caught",        v3("padding"),          "REFUTED"),
    ("V3 load-bearing clause passes",   v3("real"),             "PROVED"),
    ("V4 pure pass-through caught",     v4("pushed"),           "REFUTED"),
    ("V4 three-layer push caught",      v4("pushed_chain"),     "REFUTED"),
    ("V4 genuine discharge passes",     v4("discharged"),       "PROVED"),
    ("variance: strengthening breaks callers", variance("strengthened"), "REFUTED"),
    ("variance: weakening is safe",     variance("weakened"),   "PROVED"),
    ("fresh function unconstrained",    authored_fresh(),       "REFUTED"),
]

if __name__ == "__main__":
    print(f"{'check':<44}{'got':<9}{'exp':<9}{'ok':<4}{'cost':>9}  stable")
    print("-" * 88)
    fails = 0
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=300)
        try:
            d = json.loads(raw)
        except Exception:
            print(f"{name:<44}{raw}")
            fails += 1
            continue
        ok = "yes" if d["v"] == expect else "NO"
        if ok == "NO":
            fails += 1
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<44}{d['v']:<9}{expect:<9}{ok:<4}{cost:>9}  "
              f"{'yes' if d['stable'] else 'NO'}")
    print(f"\nmismatches: {fails}")
