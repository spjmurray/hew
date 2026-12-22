#!/usr/bin/env python3
"""
Rig 1 -- space-bound composition.

Space signature is TWO numbers, not one:
    peak(n)      high-water during the call, relative to entry
    retained(n)  allocated in the CALLER's region, survives the return

Region composition:
    seq, result live:  peak = max(peak_f, retained_f + peak_g)
    seq, scratch dead: peak = max(peak_f, peak_g)
"""
from runner import guarded

CASES = []
def case(group, label, secs=20):
    def deco(f):
        CASES.append((group, label, f, secs)); return f
    return deco

def _mk():
    from z3 import (Solver, Int, Ints, IntSort, RecFunction, RecAddDefinition,
                    ForAll, Implies, And, Or, Not, If, unsat, sat, unknown)
    return locals()

def prove(build, secs_ms=8000):
    """build(z3ns) -> (goal, assumptions). Prove by refutation."""
    import z3
    goal, hyps = build(z3)
    s = z3.Solver(); s.set("timeout", secs_ms)
    for h in hyps: s.add(h)
    s.add(z3.Not(goal))
    r = s.check()
    if r == z3.unsat: return "PROVED"
    if r == z3.sat:   return "REFUTED " + str(s.model())
    return "UNKNOWN"

def zmax(z3, a, b): return z3.If(a >= b, a, b)

# ---------------------------------------------------------------- A
def _A_defs(z3):
    s_sz = z3.Int('s'); n = z3.Int('n')
    peak = z3.RecFunction('peakA', z3.IntSort(), z3.IntSort())
    z3.RecAddDefinition(peak, [n], z3.If(n <= 0, 0, zmax(z3, peak(n-1), s_sz)))
    return s_sz, peak

@case("A. scratch loop: peak(n)=max(peak(n-1),s), retained=0", "naive, symbolic n")
def a1():
    def b(z3):
        s_sz, peak = _A_defs(z3); n = z3.Int('n')
        return z3.ForAll([n], z3.Implies(n >= 0, peak(n) == s_sz)), [s_sz > 0]
    return prove(b)

def _a_concrete(k):
    def f():
        def b(z3):
            s_sz, peak = _A_defs(z3)
            return peak(k) == s_sz, [s_sz > 0]
        return prove(b)
    return f
for k in (1, 5, 20, 100, 1000):
    case("A. scratch loop: peak(n)=max(peak(n-1),s), retained=0", f"concrete n={k}")(_a_concrete(k))

@case("A. scratch loop: peak(n)=max(peak(n-1),s), retained=0", "induction step P(k)->P(k+1)")
def a3():
    def b(z3):
        s_sz, peak = _A_defs(z3); k = z3.Int('k')
        return z3.Implies(z3.And(k >= 0, peak(k) == s_sz), peak(k+1) == s_sz), [s_sz > 0]
    return prove(b)

# ---------------------------------------------------------------- B
def _B_defs(z3):
    s_sz = z3.Int('s'); r_sz = z3.Int('r'); n = z3.Int('n')
    ret  = z3.RecFunction('retB',  z3.IntSort(), z3.IntSort())
    peak = z3.RecFunction('peakB', z3.IntSort(), z3.IntSort())
    z3.RecAddDefinition(ret,  [n], z3.If(n <= 0, 0, ret(n-1) + r_sz))
    z3.RecAddDefinition(peak, [n], z3.If(n <= 0, 0, zmax(z3, peak(n-1), ret(n-1) + s_sz)))
    return s_sz, r_sz, ret, peak

@case("B. retaining loop: peak=max(peak(n-1), ret(n-1)+s)", "naive, symbolic n")
def b1():
    def b(z3):
        s_sz, r_sz, ret, peak = _B_defs(z3); n = z3.Int('n')
        return z3.ForAll([n], z3.Implies(n >= 0, peak(n) <= r_sz*n + s_sz)), [s_sz > 0, r_sz > 0]
    return prove(b)

def _b_concrete(k):
    def f():
        def b(z3):
            s_sz, r_sz, ret, peak = _B_defs(z3)
            return peak(k) <= r_sz*k + s_sz, [s_sz > 0, r_sz > 0]
        return prove(b)
    return f
for k in (1, 5, 20, 100, 1000):
    case("B. retaining loop: peak=max(peak(n-1), ret(n-1)+s)", f"concrete n={k}")(_b_concrete(k))

@case("B. retaining loop: peak=max(peak(n-1), ret(n-1)+s)", "base case n=0")
def b3():
    def b(z3):
        s_sz, r_sz, ret, peak = _B_defs(z3)
        return peak(0) <= s_sz, [s_sz > 0, r_sz > 0]
    return prove(b)

@case("B. retaining loop: peak=max(peak(n-1), ret(n-1)+s)", "induction step P(k)->P(k+1)")
def b4():
    def b(z3):
        s_sz, r_sz, ret, peak = _B_defs(z3); k = z3.Int('k')
        # needs the retained lemma too: ret(k) == r*k
        return z3.Implies(z3.And(k >= 0, peak(k) <= r_sz*k + s_sz, ret(k) == r_sz*k),
                          peak(k+1) <= r_sz*(k+1) + s_sz), [s_sz > 0, r_sz > 0]
    return prove(b)

@case("B. retaining loop: peak=max(peak(n-1), ret(n-1)+s)", "aux lemma ret(k)==r*k, step")
def b5():
    def b(z3):
        s_sz, r_sz, ret, peak = _B_defs(z3); k = z3.Int('k')
        return z3.Implies(z3.And(k >= 0, ret(k) == r_sz*k), ret(k+1) == r_sz*(k+1)), [r_sz > 0]
    return prove(b)

# ---------------------------------------------------------------- C
def _C_defs(z3):
    r_sz = z3.Int('r'); n = z3.Int('n')
    peak = z3.RecFunction('peakC', z3.IntSort(), z3.IntSort())
    z3.RecAddDefinition(peak, [n], z3.If(n <= 1, 0, r_sz*(n/2) + peak(n/2)))
    return r_sz, peak

@case("C. divide & conquer: peak(n)=r*(n/2)+peak(n/2)", "naive, symbolic n")
def c1():
    def b(z3):
        r_sz, peak = _C_defs(z3); n = z3.Int('n')
        return z3.ForAll([n], z3.Implies(n >= 1, peak(n) <= r_sz*n)), [r_sz > 0]
    return prove(b)

def _c_concrete(k):
    def f():
        def b(z3):
            r_sz, peak = _C_defs(z3)
            return peak(k) <= r_sz*k, [r_sz > 0]
        return prove(b)
    return f
for k in (2, 8, 64, 1024, 1 << 20):
    case("C. divide & conquer: peak(n)=r*(n/2)+peak(n/2)", f"concrete n={k}")(_c_concrete(k))

@case("C. divide & conquer: peak(n)=r*(n/2)+peak(n/2)", "strong induction step", secs=40)
def c3():
    def b(z3):
        r_sz, peak = _C_defs(z3); k = z3.Int('k'); m = z3.Int('m')
        return z3.Implies(
            z3.And(k >= 2, z3.ForAll([m], z3.Implies(z3.And(m >= 1, m < k), peak(m) <= r_sz*m))),
            peak(k) <= r_sz*k), [r_sz > 0]
    return prove(b, 30000)

# ---------------------------------------------------------------- D
@case("D. admission control at the boundary", "accept implies budget not exceeded")
def d1():
    def b(z3):
        s_sz, r_sz, n, B, used = z3.Ints('s r n B used')
        return z3.Implies(r_sz*n + s_sz <= B - used, used + r_sz*n + s_sz <= B), \
               [s_sz > 0, r_sz > 0, B > 0, used >= 0, used <= B, n >= 0]
    return prove(b)

@case("D. admission control at the boundary", "bound is linear -> decision is O(1)")
def d2():
    def b(z3):
        s_sz, r_sz, n, B, used = z3.Ints('s r n B used')
        return z3.Or(r_sz*n + s_sz <= B - used, r_sz*n + s_sz > B - used), \
               [s_sz > 0, r_sz > 0, B > 0, used >= 0, n >= 0]
    return prove(b)

# ---------------------------------------------------------------- run
if __name__ == "__main__":
    import time
    cur = None
    for group, label, fn, secs in CASES:
        if group != cur:
            print("\n" + "="*74); print(group); print("="*74); cur = group
        t0 = time.time()
        res = guarded(fn, secs=secs)
        dt = time.time() - t0
        head = res.split()[0] if isinstance(res, str) else str(res)
        print(f"  {label:<34} {head:<10} {dt:6.2f}s")
        if head.startswith("REFUTED"):
            print(f"      {res[8:][:200]}")
