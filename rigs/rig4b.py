#!/usr/bin/env python3
"""
Rig 4b -- corrected model.

Rig 4 refuted the level rule, and the counterexample was honest: I had not
axiomatised ownership. It produced a world where every task holds every
channel and two tasks block on the same one. Linearity forbids the first;
duality forbids the second. Both are already in the design.

Model:
  peer(c)        the other endpoint of c; involutive, never itself
  holds(t,c)     exclusive -- one owner per endpoint (linearity)
  blocked(t)     the endpoint t waits on; a task holds what it waits on
  lvl(c)         channel level, shared by both endpoints

  LEVEL  holds(t,d), d != blocked(t)  ->  lvl(d) > lvl(blocked(t))
  DUAL   not both endpoints of a channel blocked simultaneously
         (session duality: the two ends have dual types)

  wait edge a -> x   iff  x owns peer(blocked(a))
"""
import hashlib, json
from runner import guarded

BUDGETS = [10_000, 100_000, 1_000_000, 10_000_000]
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
        wit = "; ".join(f"{d.name()}={m[d]}" for d in m.decls())[:220]
    try: cost = s.statistics().get_key_value("rlimit count")
    except Exception: cost = -1
    return {"v": v, "cost": cost, "wit": wit,
            "sha": hashlib.sha256(txt.encode()).hexdigest()[:12] if smt else None}


def probe(build):
    def run():
        need = cost = None
        for b in BUDGETS:
            r = _solve(build, b, 0)
            if r["v"] in ("PROVED", "REFUTED"):
                need, cost = b, r["cost"]; break
        top = _solve(build, BUDGETS[-1], 0, smt=True)
        vs = {_solve(build, BUDGETS[-1], sd)["v"] for sd in SEEDS}
        return json.dumps({"v": top["v"], "need": need, "cost": cost, "sha": top["sha"],
                           "stable": len(vs) == 1, "wit": top["wit"]})
    return run


def base(z3, level=True, dual=True, linear=True):
    T, C = z3.DeclareSort('Task'), z3.DeclareSort('Chan')
    peer    = z3.Function('peer', C, C)
    holds   = z3.Function('holds', T, C, z3.BoolSort())
    blocked = z3.Function('blocked_on', T, C)
    lvl     = z3.Function('lvl', C, z3.IntSort())
    t, u = z3.Consts('t u', T); c = z3.Const('c', C); d = z3.Const('d', C)

    ax = [
        z3.ForAll([c], peer(peer(c)) == c),
        z3.ForAll([c], peer(c) != c),
        z3.ForAll([c], lvl(peer(c)) == lvl(c)),
        z3.ForAll([t], holds(t, blocked(t))),           # you wait on what you own
    ]
    if linear:
        ax.append(z3.ForAll([t, u, c], z3.Implies(z3.And(holds(t, c), holds(u, c)), t == u)))
    if level:
        ax.append(z3.ForAll([t, d], z3.Implies(z3.And(holds(t, d), d != blocked(t)),
                                               lvl(d) > lvl(blocked(t)))))
    if dual:
        ax.append(z3.ForAll([t, u], z3.Implies(blocked(u) == peer(blocked(t)), t == u)))
    return T, C, peer, holds, blocked, lvl, ax


def waits(z3, peer, holds, blocked, a, x):
    return z3.And(a != x, holds(x, peer(blocked(a))))


def rank_drops(**flags):
    def b(z3):
        T, C, peer, holds, blocked, lvl, ax = base(z3, **flags)
        a, x = z3.Consts('a x', T)
        goal = z3.ForAll([a, x], z3.Implies(waits(z3, peer, holds, blocked, a, x),
                                            lvl(blocked(a)) > lvl(blocked(x))))
        return goal, ax
    return b


def no_cycle(k, **flags):
    def b(z3):
        T, C, peer, holds, blocked, lvl, ax = base(z3, **flags)
        ts = [z3.Const(f't{i}', T) for i in range(k)]
        cyc = z3.And([waits(z3, peer, holds, blocked, ts[i], ts[(i+1) % k]) for i in range(k)])
        return z3.Not(cyc), ax
    return b


TESTS = [
    ("rank drops: level+dual+linear",     rank_drops(),                        "PROVED"),
    ("  drop level rule",                 rank_drops(level=False),             "REFUTED"),
    ("  drop duality",                    rank_drops(dual=False),              "REFUTED"),
    ("  drop linearity",                  rank_drops(linear=False),            "REFUTED"),
    ("no 2-cycle",                        no_cycle(2),                         "PROVED"),
    ("no 3-cycle",                        no_cycle(3),                         "PROVED"),
    ("no 4-cycle",                        no_cycle(4),                         "PROVED"),
    ("no 5-cycle",                        no_cycle(5),                         "PROVED"),
    ("no 6-cycle",                        no_cycle(6),                         "PROVED"),
]

if __name__ == "__main__":
    print(f"{'claim':<34}{'got':<9}{'exp':<9}{'ok':<4}{'budget':>12}{'cost':>10}  stable")
    print("-" * 84)
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=300)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<34}{raw}"); continue
        ok = "yes" if d["v"] == expect else "NO"
        need = f"{d['need']:,}" if d['need'] else "-"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<34}{d['v']:<9}{expect:<9}{ok:<4}{need:>12}{cost:>10}  "
              f"{'yes' if d['stable'] else 'NO'}")
