#!/usr/bin/env python3
"""
Rig 3 -- the allocator's exhaustion arm.

    ensures match result {
      ok c      => free(pool, taken, want, c)
      Exhausted => no c: Cidr . free(pool, taken, want, c)
    }

The second arm is a claim over the whole 32-bit space. Two encodings measured:
  BV   -- base as BitVec32, covers/disjoint by prefix masking (the honest one)
  INT  -- cidr as an integer interval [lo, hi), covers/disjoint by containment
"""
import hashlib, json
from runner import guarded

BUDGETS = [10_000, 100_000, 1_000_000, 10_000_000, 100_000_000]
SEEDS = [0, 1, 7]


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
    wit = ""
    if r == z3.sat:
        m = s.model()
        wit = " ".join(f"{d.name()}={m[d]}" for d in m.decls())[:150]
    try: cost = s.statistics().get_key_value("rlimit count")
    except Exception: cost = -1
    return {"v": v, "cost": cost, "wit": wit,
            "sha": hashlib.sha256(txt.encode()).hexdigest()[:12] if smt else None}


def probe(build, seeds=SEEDS):
    def run():
        need = cost = None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["v"] in ("PROVED", "REFUTED"):
                need, cost = b, r["cost"]; break
        top = _solve(build, BUDGETS[-1], 0, smt=True)
        vs = {_solve(build, BUDGETS[-1], sd)["v"] for sd in seeds}
        return json.dumps({"v": top["v"], "need": need, "cost": cost, "sha": top["sha"],
                           "stable": len(vs) == 1, "wit": top["wit"]})
    return run


# ---------------------------------------------------------------- BV encoding
def bv_env(z3):
    W = 32
    def mask(p):                       # netmask(p) = ~0 << (32 - p); p=32 -> all ones
        return z3.BitVecVal(-1, W) << (z3.BitVecVal(W, W) - p)
    def covers(ob, op, ib, ip):        # outer (ob/op) covers inner (ib/ip)
        return z3.And(ip >= op, (ib & mask(op)) == ob)
    def disjoint(ab, ap, bb, bp):
        return z3.And(z3.Not(covers(ab, ap, bb, bp)), z3.Not(covers(bb, bp, ab, ap)))
    def norm(b, p):
        return z3.And(z3.ULE(p, z3.BitVecVal(W, W)), (b & mask(p)) == b)
    return mask, covers, disjoint, norm


def bv_exhausted(pool_base, pool_pref, taken, want):
    """Goal: no normalised /want block inside pool is disjoint from every taken block."""
    def b(z3):
        W = 32
        mask, covers, disjoint, norm = bv_env(z3)
        cb = z3.BitVec('c_base', W)
        pb = z3.BitVecVal(pool_base, W); pp = z3.BitVecVal(pool_pref, W)
        wp = z3.BitVecVal(want, W)
        tb = [(z3.BitVecVal(x, W), z3.BitVecVal(y, W)) for x, y in taken]
        candidate = z3.And(norm(cb, wp), covers(pb, pp, cb, wp))
        clash = z3.Or([z3.Not(disjoint(cb, wp, x, y)) for x, y in tb]) if tb else z3.BoolVal(False)
        return z3.ForAll([cb], z3.Implies(candidate, clash)), []
    return b


# --------------------------------------------------------------- INT encoding
def int_exhausted(pool_lo, pool_size, taken_los, block):
    """Same claim over integer intervals: [lo, lo+block) aligned inside the pool."""
    def b(z3):
        c = z3.Int('c_lo'); k = z3.Int('k')
        cand = z3.And(c >= pool_lo, c + block <= pool_lo + pool_size,
                      c == pool_lo + block * k, k >= 0)
        clash = z3.Or([z3.And(c < t + block, t < c + block) for t in taken_los]) \
                if taken_los else z3.BoolVal(False)
        return z3.ForAll([c, k], z3.Implies(cand, clash)), []
    return b


# ------------------------------------------------------------------ scenarios
POOL_B, POOL_P = 0x0A000000, 8          # 10.0.0.0/8


def tiling(want):
    """Every /want block inside the /8, laid out by the cursor sweep."""
    n = 1 << (want - POOL_P)
    size = 1 << (32 - want)
    return [(POOL_B + i * size, want) for i in range(n)], n, size


TESTS = []

# 1. sanity: space remains -> exhaustion must be refutable
TESTS.append(("BV  space remains (2 of 256 taken, /24)",
              bv_exhausted(POOL_B, POOL_P, [(0x0A000000, 24), (0x0A000100, 24)], 24),
              "REFUTED"))

# 2/3/4/5. full tiling at increasing fan-out
for want in (9, 10, 12, 16):
    tk, n, _ = tiling(want)
    TESTS.append((f"BV  full tiling /{want}  ({n} blocks)",
                  bv_exhausted(POOL_B, POOL_P, tk, want), "PROVED"))

# 6. one hole in the tiling -> must be refutable, witness names the gap
tk, n, _ = tiling(10)
TESTS.append((f"BV  tiling /10 minus one block",
              bv_exhausted(POOL_B, POOL_P, tk[:-1], 10), "REFUTED"))

# 7-10. same shapes under the interval abstraction
for want in (9, 10, 12, 16):
    tk, n, size = tiling(want)
    TESTS.append((f"INT full tiling /{want}  ({n} blocks)",
                  int_exhausted(POOL_B, 1 << (32 - POOL_P), [b for b, _ in tk], size),
                  "PROVED"))

if __name__ == "__main__":
    print(f"{'claim':<40}{'got':<9}{'exp':<9}{'ok':<4}{'budget':>13}{'cost':>13}  stable")
    print("-" * 96)
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=600)
        try:
            d = json.loads(raw)
        except Exception:
            print(f"{name:<40}{raw}"); continue
        ok = "yes" if d["v"] == expect else "NO"
        need = f"{d['need']:,}" if d['need'] else "-"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<40}{d['v']:<9}{expect:<9}{ok:<4}{need:>13}{cost:>13}  "
              f"{'yes' if d['stable'] else 'NO'}")
        if d["wit"]:
            print(f"     witness: {d['wit']}")
