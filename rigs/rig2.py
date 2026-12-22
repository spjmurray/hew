#!/usr/bin/env python3
"""
Rig 2 -- does `space` survive a resumed continuation?

Model of `let x = op(a) in rest` under a handler that resumes k times:
    cap    bytes live at the suspension point, captured by the continuation
    pk_r   peak of `rest`
    rt_r   retained by `rest` (survives into the caller's region)
    ob_r   linear obligations held by the continuation (must be consumed once)

k sequential resumptions, results accumulated:
    peak(k)     = cap + (k-1)*rt_r + pk_r
    retained(k) = k*rt_r
    discharged(k) = k*ob_r

What the compiler computes if it assumes linear control flow:
    peak_lin = cap + pk_r      retained_lin = rt_r
"""
import hashlib, json
from runner import guarded

BUDGETS = [1_000, 10_000, 100_000, 1_000_000, 10_000_000]
SEEDS = [0, 1, 7, 42]


def _solve(build, rlimit, seed, smt=False):
    import z3
    z3.set_param("smt.random_seed", seed); z3.set_param("sat.random_seed", seed)
    goal, hyps = build(z3)
    s = z3.Solver(); s.set("rlimit", rlimit); s.set("random_seed", seed)
    for h in hyps: s.add(h)
    s.add(z3.Not(goal))
    txt = s.to_smt2() if smt else ""
    r = s.check()
    v = "PROVED" if r == z3.unsat else ("REFUTED" if r == z3.sat else "UNKNOWN")
    model = str(s.model()) if r == z3.sat else ""
    try: cost = s.statistics().get_key_value("rlimit count")
    except Exception: cost = -1
    return {"v": v, "cost": cost, "model": model,
            "sha": hashlib.sha256(txt.encode()).hexdigest()[:12] if smt else None}


def probe(build):
    def run():
        need = cost = None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["v"] in ("PROVED", "REFUTED"):
                need, cost = b, r["cost"]; break
        top = _solve(build, BUDGETS[-1], 0, smt=True)
        vs = {_solve(build, BUDGETS[-1], sd)["v"] for sd in SEEDS for _ in (0, 1)}
        return json.dumps({"v": top["v"], "need": need, "cost": cost, "sha": top["sha"],
                           "stable": len(vs) == 1, "model": top["model"][:160]})
    return run


def E(z3):
    cap, pk_r, rt_r, ob_r, k = z3.Ints('cap pk_r rt_r ob_r k')
    peak = cap + (k - 1) * rt_r + pk_r
    ret = k * rt_r
    disch = k * ob_r
    peak_lin = cap + pk_r
    ret_lin = rt_r
    base = [cap >= 0, pk_r >= 0, rt_r >= 0, ob_r >= 0, k >= 0]
    return dict(cap=cap, pk_r=pk_r, rt_r=rt_r, ob_r=ob_r, k=k, peak=peak, ret=ret,
                disch=disch, peak_lin=peak_lin, ret_lin=ret_lin, base=base)


# 1. one-shot: the linear bound is exact
def t1(z3):
    e = E(z3)
    g = z3.And(e['peak'] == e['peak_lin'], e['ret'] == e['ret_lin'])
    return g, e['base'] + [e['k'] == 1]

# 2. multi-shot against the linear bound -- expect a counterexample
def t2(z3):
    e = E(z3)
    return e['peak'] <= e['peak_lin'], e['base'] + [e['k'] >= 1]

# 3. the corrected bound, any k
def t3(z3):
    e = E(z3)
    return e['peak'] <= e['cap'] + (e['k'] - 1) * e['rt_r'] + e['pk_r'], e['base'] + [e['k'] >= 1]

# 4. restrict to one-shot and the linear bound is sound again
def t4(z3):
    e = E(z3)
    return z3.And(e['peak'] <= e['peak_lin'], e['ret'] <= e['ret_lin']), \
           e['base'] + [e['k'] >= 1, e['k'] <= 1]

# 5. admission control admitted on the linear bound, then multi-shot runs
def t5(z3):
    e = E(z3); B, used = z3.Ints('B used')
    admitted = used + e['peak_lin'] <= B
    return z3.Implies(admitted, used + e['peak'] <= B), \
           e['base'] + [e['k'] >= 1, B > 0, used >= 0]

# 6. same, with one-shot enforced
def t6(z3):
    e = E(z3); B, used = z3.Ints('B used')
    admitted = used + e['peak_lin'] <= B
    return z3.Implies(admitted, used + e['peak'] <= B), \
           e['base'] + [e['k'] == 1, B > 0, used >= 0]

# 7. linearity: obligations discharged exactly once iff k == 1
def t7(z3):
    e = E(z3)
    return z3.Implies(e['ob_r'] > 0, z3.And(e['disch'] == e['ob_r']) == (e['k'] == 1)), e['base']

# 8. abort (k=0) drops the continuation's linear obligations
def t8(z3):
    e = E(z3)
    return e['disch'] == e['ob_r'], e['base'] + [e['k'] == 0, e['ob_r'] > 0]

# 9. nested handlers compose under one-shot
def t9(z3):
    cap1, cap2, pk, rt = z3.Ints('cap1 cap2 pk rt')
    inner = cap2 + pk
    outer = cap1 + inner
    return outer == cap1 + cap2 + pk, [cap1 >= 0, cap2 >= 0, pk >= 0, rt >= 0]

TESTS = [
    ("1 one-shot: linear bound exact",        t1, "PROVED"),
    ("2 multi-shot vs linear bound",          t2, "REFUTED"),
    ("3 corrected bound, any k",              t3, "PROVED"),
    ("4 k<=1: linear bound sound",            t4, "PROVED"),
    ("5 admission + multi-shot",              t5, "REFUTED"),
    ("6 admission + one-shot",                t6, "PROVED"),
    ("7 obligations discharged once iff k=1", t7, "PROVED"),
    ("8 abort k=0 discharges obligations",    t8, "REFUTED"),
    ("9 nested handlers compose",             t9, "PROVED"),
]

if __name__ == "__main__":
    print(f"{'claim':<38} {'got':<9}{'expected':<9}{'ok':<4}{'cost':>8}  stable  sha")
    print("-" * 90)
    for name, build, expect in TESTS:
        d = json.loads(guarded(probe(build), secs=180))
        ok = "yes" if d["v"] == expect else "NO"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<38} {d['v']:<9}{expect:<9}{ok:<4}{cost:>8}  "
              f"{'yes' if d['stable'] else 'NO':<6}  {d['sha']}")
        if d["model"]:
            print(f"     counterexample: {d['model']}")
