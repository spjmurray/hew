#!/usr/bin/env python3
"""
Rig 5 -- (a) why the linearity leg didn't refute, (b) deadlines vs the level rule.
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

# ---- (a) is exclusive ownership derivable from the rest? --------------------
def linearity_derivable():
    """Ask directly: do the other axioms already force one owner per endpoint?"""
    def b(z3):
        T, C = z3.DeclareSort('Task'), z3.DeclareSort('Chan')
        peer = z3.Function('peer', C, C); holds = z3.Function('holds', T, C, z3.BoolSort())
        blocked = z3.Function('blocked_on', T, C); lvl = z3.Function('lvl', C, z3.IntSort())
        t, u = z3.Consts('t u', T); c = z3.Const('c', C); d = z3.Const('d', C)
        ax = [z3.ForAll([c], peer(peer(c)) == c), z3.ForAll([c], peer(c) != c),
              z3.ForAll([c], lvl(peer(c)) == lvl(c)),
              z3.ForAll([t], holds(t, blocked(t))),
              z3.ForAll([t, d], z3.Implies(z3.And(holds(t, d), d != blocked(t)),
                                           lvl(d) > lvl(blocked(t)))),
              z3.ForAll([t, u], z3.Implies(blocked(u) == peer(blocked(t)), t == u))]
        goal = z3.ForAll([t, u, c], z3.Implies(z3.And(holds(t, c), holds(u, c)), t == u))
        return goal, ax
    return b

def duality_too_strong():
    """My DUAL axiom says no two tasks block on paired endpoints -- does it alone
       already collapse the wait relation, making the whole proof vacuous?"""
    def b(z3):
        T, C = z3.DeclareSort('Task'), z3.DeclareSort('Chan')
        peer = z3.Function('peer', C, C); holds = z3.Function('holds', T, C, z3.BoolSort())
        blocked = z3.Function('blocked_on', T, C)
        a, x = z3.Consts('a x', T); c = z3.Const('c', C)
        ax = [z3.ForAll([c], peer(peer(c)) == c), z3.ForAll([c], peer(c) != c),
              z3.ForAll([t := z3.Const('t', T)], holds(t, blocked(t))),
              z3.ForAll([t, u := z3.Const('u', T)],
                        z3.Implies(blocked(u) == peer(blocked(t)), t == u))]
        # can ANY wait edge exist at all?
        return z3.Not(z3.Exists([a, x], z3.And(a != x, holds(x, peer(blocked(a)))))), ax
    return b

# ---- (b) deadlines ---------------------------------------------------------
def dl(mode):
    """mode: 'two_waits'  task blocks on channel AND timer simultaneously
             'branch'     timeout is a branch of the same session (one endpoint)
             'timer_task' a never-blocked timer task also writes the peer"""
    def b(z3):
        T, C = z3.DeclareSort('Task'), z3.DeclareSort('Chan')
        peer = z3.Function('peer', C, C); holds = z3.Function('holds', T, C, z3.BoolSort())
        blocked = z3.Function('blocked_on', T, C); lvl = z3.Function('lvl', C, z3.IntSort())
        timer = z3.Function('timer_of', T, C)      # second endpoint waited on
        t, u = z3.Consts('t u', T); c = z3.Const('c', C); d = z3.Const('d', C)
        ax = [z3.ForAll([c], peer(peer(c)) == c), z3.ForAll([c], peer(c) != c),
              z3.ForAll([c], lvl(peer(c)) == lvl(c)),
              z3.ForAll([t], holds(t, blocked(t))),
              z3.ForAll([t, u, c], z3.Implies(z3.And(holds(t, c), holds(u, c)), t == u)),
              z3.ForAll([t, d], z3.Implies(z3.And(holds(t, d), d != blocked(t)),
                                           lvl(d) > lvl(blocked(t)))),
              z3.ForAll([t, u], z3.Implies(blocked(u) == peer(blocked(t)), t == u))]
        a, x = z3.Consts('a x', T)
        if mode == "two_waits":
            ax += [z3.ForAll([t], z3.And(holds(t, timer(t)), timer(t) != blocked(t)))]
            waits = lambda p, q: z3.And(p != q, z3.Or(holds(q, peer(blocked(p))),
                                                      holds(q, peer(timer(p)))))
        elif mode == "branch":
            waits = lambda p, q: z3.And(p != q, holds(q, peer(blocked(p))))
        else:  # timer_task: a third party may hold the peer of anything
            tk = z3.Const('tick', T)
            ax += [z3.ForAll([c], z3.Implies(holds(tk, c), blocked(tk) == c))]
            waits = lambda p, q: z3.And(p != q, holds(q, peer(blocked(p))))
        goal = z3.ForAll([a, x], z3.Implies(waits(a, x), lvl(blocked(a)) > lvl(blocked(x))))
        return goal, ax
    return b

TESTS = [
    ("linearity derivable from the rest?", linearity_derivable(), "PROVED = my leg was redundant"),
    ("duality alone kills all wait edges?", duality_too_strong(),  "PROVED = model vacuous"),
    ("deadline: wait on channel + timer",  dl("two_waits"),        "?"),
    ("deadline: timeout as session branch", dl("branch"),          "?"),
    ("deadline: separate timer task",      dl("timer_task"),       "?"),
]

if __name__ == "__main__":
    print(f"{'claim':<38}{'verdict':<10}{'budget':>12}{'cost':>10}  stable   note")
    print("-" * 96)
    for name, build, note in TESTS:
        raw = guarded(probe(build), secs=300)
        try: d = json.loads(raw)
        except Exception:
            print(f"{name:<38}{raw}"); continue
        need = f"{d['need']:,}" if d['need'] else "-"
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<38}{d['v']:<10}{need:>12}{cost:>10}  "
              f"{'yes' if d['stable'] else 'NO':<7}  {note}")
