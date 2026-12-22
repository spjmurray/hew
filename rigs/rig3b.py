#!/usr/bin/env python3
"""
Rig 3b -- the exhaustion arm with a SYMBOLIC taken set.

Concrete tilings proved (rig3). The real obligation is unbounded: the sweep ran
to the end of the pool, so nothing is free -- for any pool, any want.

Encoding: taken is an uninterpreted map i -> base, laid out by the cursor
    taken(i) = pool.base + i*size,  i < N,  N = 2^(want - pool.prefix)
Goal: no normalised /want block inside pool is disjoint from all of them.
"""
import hashlib, json
from runner import guarded

BUDGETS = [10_000, 100_000, 1_000_000, 10_000_000, 50_000_000]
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
    try: cost = s.statistics().get_key_value("rlimit count")
    except Exception: cost = -1
    return {"v": v, "cost": cost, "sha": hashlib.sha256(txt.encode()).hexdigest()[:12] if smt else None}


def probe(build):
    def run():
        need = cost = None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["v"] in ("PROVED", "REFUTED"):
                need, cost = b, r["cost"]; break
        top = _solve(build, BUDGETS[-1], 0, smt=True)
        vs = {_solve(build, BUDGETS[-1], sd)["v"] for sd in SEEDS}
        return json.dumps({"v": top["v"], "need": need, "cost": cost,
                           "sha": top["sha"], "stable": len(vs) == 1})
    return run


W = 32
def env(z3):
    def mask(p): return z3.BitVecVal(-1, W) << (z3.BitVecVal(W, W) - p)
    def covers(ob, op, ib, ip): return z3.And(z3.UGE(ip, op), (ib & mask(op)) == ob)
    def disjoint(ab, ap, bb, bp):
        return z3.And(z3.Not(covers(ab, ap, bb, bp)), z3.Not(covers(bb, bp, ab, ap)))
    def norm(b, p): return z3.And(z3.ULE(p, z3.BitVecVal(W, W)), (b & mask(p)) == b)
    return mask, covers, disjoint, norm


def sweep_axioms(z3, lemma=False):
    """Symbolic pool/want, cursor-laid taken set. Returns (hyps, pieces)."""
    mask, covers, disjoint, norm = env(z3)
    pb, pp, wp = z3.BitVecs('pool_base pool_pref want', W)
    taken = z3.Function('taken', z3.BitVecSort(W), z3.BitVecSort(W))
    i = z3.BitVec('i', W)
    size = z3.BitVecVal(1, W) << (z3.BitVecVal(W, W) - wp)   # bytes per /want block
    N = z3.BitVecVal(1, W) << (wp - pp)                      # blocks in the pool
    hyps = [
        z3.ULE(pp, wp), z3.ULE(wp, z3.BitVecVal(32, W)), z3.UGT(pp, z3.BitVecVal(0, W)),
        norm(pb, pp),
        z3.ForAll([i], z3.Implies(z3.ULT(i, N), taken(i) == pb + i * size)),
    ]
    return (pb, pp, wp, taken, size, N, hyps, mask, covers, disjoint, norm)


def naive():
    def b(z3):
        pb, pp, wp, taken, size, N, hyps, mask, covers, disjoint, norm = sweep_axioms(z3)
        cb = z3.BitVec('c_base', W); j = z3.BitVec('j', W)
        cand = z3.And(norm(cb, wp), covers(pb, pp, cb, wp))
        clash = z3.Exists([j], z3.And(z3.ULT(j, N), z3.Not(disjoint(cb, wp, taken(j), wp))))
        return z3.ForAll([cb], z3.Implies(cand, clash)), hyps
    return b


def with_index_lemma():
    """Hand the solver the witness: every candidate IS the k-th block of the sweep."""
    def b(z3):
        pb, pp, wp, taken, size, N, hyps, mask, covers, disjoint, norm = sweep_axioms(z3)
        cb = z3.BitVec('c_base', W); k = z3.BitVec('k', W); j = z3.BitVec('j', W)
        cand = z3.And(norm(cb, wp), covers(pb, pp, cb, wp))
        # LEMMA: candidate -> exists k < N with c = pool.base + k*size
        lemma = z3.ForAll([cb], z3.Implies(cand,
                    z3.Exists([k], z3.And(z3.ULT(k, N), cb == pb + k * size))))
        clash = z3.Exists([j], z3.And(z3.ULT(j, N), z3.Not(disjoint(cb, wp, taken(j), wp))))
        return z3.ForAll([cb], z3.Implies(cand, clash)), hyps + [lemma]
    return b


def lemma_itself():
    """Is the index lemma itself provable, or is it the hand-written one?"""
    def b(z3):
        pb, pp, wp, taken, size, N, hyps, mask, covers, disjoint, norm = sweep_axioms(z3)
        cb = z3.BitVec('c_base', W); k = z3.BitVec('k', W)
        cand = z3.And(norm(cb, wp), covers(pb, pp, cb, wp))
        return z3.ForAll([cb], z3.Implies(cand,
                    z3.Exists([k], z3.And(z3.ULT(k, N), cb == pb + k * size)))), hyps
    return b


def reflexive_sanity():
    """Self-overlap: a block always clashes with itself. Guards against vacuity."""
    def b(z3):
        mask, covers, disjoint, norm = env(z3)
        cb, cp = z3.BitVecs('cb cp', W)
        return z3.Implies(z3.And(norm(cb, cp), z3.ULE(cp, z3.BitVecVal(32, W))),
                          z3.Not(disjoint(cb, cp, cb, cp))), []
    return b


TESTS = [
    ("sanity: block clashes with itself", reflexive_sanity(), "PROVED"),
    ("symbolic sweep, naive",             naive(),            "?"),
    ("the index lemma itself",            lemma_itself(),     "?"),
    ("symbolic sweep + index lemma",      with_index_lemma(), "?"),
]

if __name__ == "__main__":
    print(f"{'claim':<38}{'verdict':<10}{'budget':>13}{'cost':>13}  stable")
    print("-" * 80)
    for name, build, _ in TESTS:
        raw = guarded(probe(build), secs=900)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<38}{raw}"); continue
        need = f"{d['need']:,}" if d['need'] else "-"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<38}{d['v']:<10}{need:>13}{cost:>13}  {'yes' if d['stable'] else 'NO'}")
