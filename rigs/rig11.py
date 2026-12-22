#!/usr/bin/env python3
"""
Rig 11 -- may a revision change a function's `decreases` measure?

Signature-level termination (DESIGN §12) landed with this unanswered, and
CLAUDE.md names it as the thing that blocks calling it done. The signature
variance law says a revised signature may only permit a SUBSET of what the
previous one permitted. A measure is not obviously a permission: a caller
depends on "this function terminates", not on which measure proves it. So
is measure variance a variance dimension at all, or something else?

ENCODING. States are frames; R is the back-edge relation inside one SCC.
A CYCLE in R is non-termination: the machine returns to an identical state
and loops forever. The termination obligation on an edge (s -> s') is
  m_callee(s') < m_caller(s)   and   m_caller(s) >= 0
which is exactly what the interpreter checks at a recursive call.

Each case asserts a scenario and asks whether it is consistent.
  PROVED  = the scenario is impossible = that revision is safe
  REFUTED = Z3 built a cycle = that revision can break termination

LIMITATION, stated up front. This tests CYCLE freedom over a finite
unrolling. Well-foundedness -- the `m >= 0` half, which rules out an
infinite strictly-descending chain -- is invisible to it: a finite cycle
is contradictory whether or not the measure is bounded below. Case F is
the control that demonstrates the blind spot rather than hiding it.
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
    try:
        cost = s.statistics().get_key_value("rlimit count")
    except Exception:
        cost = -1
    return {"v": v, "cost": cost}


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
                           "stable": len(vs) == 1})
    return run


def scenario(kind):
    def b(z3):
        S = z3.DeclareSort('State')
        s1, s2, s3 = z3.Consts('s1 s2 s3', S)
        # mA is function a's measure. mB1 is b's measure BEFORE the
        # revision, mB2 AFTER. mSelf is a self-recursive function's.
        mA = z3.Function('mA', S, z3.IntSort())
        mB1 = z3.Function('mB1', S, z3.IntSort())
        mB2 = z3.Function('mB2', S, z3.IntSort())
        mSelf1 = z3.Function('mSelf1', S, z3.IntSort())
        mSelf2 = z3.Function('mSelf2', S, z3.IntSort())
        F = z3.BoolVal(False)

        # ── A. control: no measure anywhere. The encoding must be able to
        #    find a cycle, or every later PROVED is vacuous.
        if kind == "A_no_measure":
            return F, [s1 != s2]

        # ── B. singleton SCC, measure revised. Only the NEW measure is
        #    asserted to discharge; the old one is not mentioned at all.
        #    Nothing outside the function ever named it.
        if kind == "B_self_revised":
            return F, [
                mSelf2(s2) < mSelf2(s1), mSelf2(s1) >= 0,   # s1 -> s2
                mSelf2(s1) < mSelf2(s2), mSelf2(s2) >= 0,   # s2 -> s1
            ]

        # ── C. control for B: the new measure does NOT discharge. B must
        #    owe its PROVED to mSelf2's constraints and not to the shape of
        #    the encoding.
        #
        #    CORRECTED. The first version of this case also asserted that
        #    the OLD measure discharged around the same cycle. Those two
        #    assertions are contradictory by themselves, so the case proved
        #    for a reason that had nothing to do with the revision, and it
        #    came back PROVED against a REFUTED prediction. The mistake was
        #    putting two program versions in one state space: the old
        #    measure constrains a run that is not this one. Recorded rather
        #    than re-marked -- see rig 9, same failure.
        if kind == "C_self_only_old_checked":
            return F, [mSelf2(s1) == mSelf2(s2)]

        # ── D. two-member SCC {a, b}. b is revised and re-verified; a is
        #    NOT recompiled, so a's outgoing obligation still names b's OLD
        #    measure. This is the real question.
        #       edge a(s1) -> b(s2):  checked when a was built, against mB1
        #       edge b(s2) -> a(s1):  re-checked now, against mB2
        if kind == "D_cross_unit_stale":
            return F, [
                mB1(s2) < mA(s1), mA(s1) >= 0,
                mA(s1) < mB2(s2), mB2(s2) >= 0,
            ]

        # ── E. same SCC, but the whole component is re-verified together,
        #    so both edges name the new measure.
        if kind == "E_scc_reverified":
            return F, [
                mB2(s2) < mA(s1), mA(s1) >= 0,
                mA(s1) < mB2(s2), mB2(s2) >= 0,
            ]

        # ── F. the stated blind spot: drop the `>= 0` half entirely. If
        #    this still PROVES, the encoding is insensitive to
        #    well-foundedness and cannot be cited for the `m >= 0` rule.
        if kind == "F_unbounded_below":
            return F, [
                mB2(s2) < mA(s1),
                mA(s1) < mB2(s2),
            ]

        # ── G. three-member SCC, one member stale. Does the D result
        #    survive a longer cycle, or was it an artefact of length 2?
        if kind == "G_three_cycle_stale":
            mC = z3.Function('mC', S, z3.IntSort())
            return F, [
                s1 != s2, s2 != s3, s1 != s3,
                mB1(s2) < mA(s1),      # a -> b, stale
                mC(s3) < mB2(s2),      # b -> c, fresh
                mA(s1) < mC(s3),       # c -> a, fresh
            ]
    return b


CASES = [
    ("A. control: no measure at all",            "A_no_measure",            "REFUTED"),
    ("B. singleton SCC, measure revised",        "B_self_revised",          "PROVED"),
    ("C. control: only the old measure checked", "C_self_only_old_checked", "REFUTED"),
    ("D. two-member SCC, one member stale",      "D_cross_unit_stale",      "REFUTED"),
    ("E. same SCC, re-verified together",        "E_scc_reverified",        "PROVED"),
    ("F. control: `m >= 0` dropped",             "F_unbounded_below",       "PROVED"),
    ("G. three-member SCC, one stale",           "G_three_cycle_stale",     "REFUTED"),
]

if __name__ == "__main__":
    print("Rig 11 -- measure variance under revision\n")
    print(f"  {'case':44} {'want':8} {'got':8} {'rlimit':>10}  stable")
    ok = True
    for label, kind, want in CASES:
        out = guarded(probe(scenario(kind)))
        try:
            r = json.loads(out)
        except Exception:
            print(f"  {label:44} {want:8} {out}")
            ok = False
            continue
        agree = r["v"] == want
        ok = ok and agree and r["stable"]
        print(f"  {label:44} {want:8} {r['v']:8} {str(r['need']):>10}  "
              f"{'yes' if r['stable'] else 'NO':6} {'' if agree else '  <-- DISAGREES'}")
    print("\n  every case agreed with its prediction" if ok
          else "\n  SOMETHING DISAGREED -- read it, do not re-mark it")
