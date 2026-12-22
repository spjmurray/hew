#!/usr/bin/env python3
"""
Rig 4 -- can deadlock freedom be made local?

Wait-for edge: task a is blocked on channel c, and task b holds c (b must act
before a proceeds). Deadlock = a cycle in that relation.

Two candidate disciplines, both stated per-declaration rather than globally:

  TREE   channels only connect a task to its spawn parent (structured
         concurrency already gives this). Rank = spawn depth.
  LEVEL  every channel carries a level; a task may block on c only if every
         channel it still holds has a STRICTLY GREATER level (Kobayashi).
         Rank = level of the channel blocked on.

Claim to discharge: the local rule implies a strictly decreasing rank along
every wait-for edge, hence no cycle of any length -- without a whole-program
graph.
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
        wit = "; ".join(f"{d.name()}={m[d]}" for d in m.decls())[:200]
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


def world(z3):
    T, C = z3.DeclareSort('Task'), z3.DeclareSort('Chan')
    blocked = z3.Function('blocked_on', T, C)     # the channel a task waits on
    holds   = z3.Function('holds', T, C, z3.BoolSort())
    lvl     = z3.Function('lvl', C, z3.IntSort())
    depth   = z3.Function('depth', T, z3.IntSort())   # spawn depth
    parent  = z3.Function('parent_chan', C, T)        # tree: c belongs to a parent task
    return T, C, blocked, holds, lvl, depth, parent


def waits(z3, blocked, holds, a, b):
    return z3.And(a != b, holds(b, blocked(a)))


# 1. no discipline -> deadlock is possible (2-cycle)
def unconstrained():
    def b(z3):
        T, C, blocked, holds, lvl, depth, parent = world(z3)
        a, x = z3.Consts('a x', T)
        goal = z3.ForAll([a, x], z3.Not(z3.And(waits(z3, blocked, holds, a, x),
                                               waits(z3, blocked, holds, x, a))))
        return goal, []
    return b


# 2. LEVEL rule -> strict decrease along every wait edge
def level_decreases():
    def b(z3):
        T, C, blocked, holds, lvl, depth, parent = world(z3)
        t = z3.Const('t', T); c = z3.Const('c', C)
        rule = z3.ForAll([t, c], z3.Implies(z3.And(holds(t, c), c != blocked(t)),
                                            lvl(c) > lvl(blocked(t))))
        a, x = z3.Consts('a x', T)
        goal = z3.ForAll([a, x], z3.Implies(waits(z3, blocked, holds, a, x),
                                            lvl(blocked(a)) > lvl(blocked(x))))
        return goal, [rule]
    return b


# 3. strict decrease -> no cycle of length 2, 3, 4  (well-foundedness in the small)
def no_cycle(k):
    def b(z3):
        T, C, blocked, holds, lvl, depth, parent = world(z3)
        a, x = z3.Consts('a x', T)
        dec = z3.ForAll([a, x], z3.Implies(waits(z3, blocked, holds, a, x),
                                           lvl(blocked(a)) > lvl(blocked(x))))
        ts = [z3.Const(f't{i}', T) for i in range(k)]
        cyc = z3.And([waits(z3, blocked, holds, ts[i], ts[(i + 1) % k]) for i in range(k)])
        return z3.Not(cyc), [dec]
    return b


# 4. TREE rule: a task only ever blocks on a channel owned by its spawn parent
def tree_decreases():
    def b(z3):
        T, C, blocked, holds, lvl, depth, parent = world(z3)
        t = z3.Const('t', T); c = z3.Const('c', C)
        rule = z3.ForAll([t], depth(parent(blocked(t))) < depth(t))
        ownership = z3.ForAll([t, c], z3.Implies(holds(t, c), parent(c) == t))
        a, x = z3.Consts('a x', T)
        goal = z3.ForAll([a, x], z3.Implies(waits(z3, blocked, holds, a, x),
                                            depth(a) > depth(x)))
        return goal, [rule, ownership]
    return b


# 5. expressiveness: can the 3-service triangle get levels at all?
def triangle_levels_exist():
    """scheduler -> placement -> quota -> scheduler. Sat = some level assignment works."""
    def b(z3):
        l1, l2, l3 = z3.Ints('l_sched l_place l_quota')
        # a cycle demands strict decrease all the way round
        cyc = z3.And(l1 > l2, l2 > l3, l3 > l1)
        return z3.Not(cyc), []     # PROVED = no such assignment = triangle rejected
    return b


# 6. the triangle broken by one task owning the conversation
def triangle_via_owner():
    """sched blocks on place and quota; neither blocks back. Levels assignable?"""
    def b(z3):
        l1, l2, l3 = z3.Ints('l_sched l_place l_quota')
        ok = z3.And(l1 > l2, l1 > l3)
        return z3.Exists([l1, l2, l3], ok), []   # PROVED = assignment exists
    return b


TESTS = [
    ("no discipline: 2-cycle impossible?", unconstrained(),        "REFUTED"),
    ("LEVEL rule -> rank strictly drops",  level_decreases(),      "PROVED"),
    ("strict drop -> no 2-cycle",          no_cycle(2),            "PROVED"),
    ("strict drop -> no 3-cycle",          no_cycle(3),            "PROVED"),
    ("strict drop -> no 4-cycle",          no_cycle(4),            "PROVED"),
    ("TREE rule -> rank strictly drops",   tree_decreases(),       "PROVED"),
    ("triangle: any level assignment?",    triangle_levels_exist(),"PROVED"),
    ("triangle via one owner: assignable", triangle_via_owner(),   "PROVED"),
]

if __name__ == "__main__":
    print(f"{'claim':<38}{'got':<9}{'exp':<9}{'ok':<4}{'budget':>12}{'cost':>10}  stable")
    print("-" * 88)
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=300)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<38}{raw}"); continue
        ok = "yes" if d["v"] == expect else "NO"
        need = f"{d['need']:,}" if d['need'] else "-"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<38}{d['v']:<9}{expect:<9}{ok:<4}{need:>12}{cost:>10}  "
              f"{'yes' if d['stable'] else 'NO'}")
        if d["wit"]:
            print(f"     witness: {d['wit']}")
