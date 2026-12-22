#!/usr/bin/env python3
"""
Rig 10 -- the three remaining review items.

A. `refutes P with witness w`   -- the missing construct
B. Lean <-> hew seam            -- nothing checks the two say the same thing
C. JWT -> handler plumbing      -- is the effect precondition actually tied
                                   to the caller's real authority?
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


# ═══════════════════════════════════════════ A. refutes P with witness w
#
# Soundness needs two things, not one: the witness must be CONSTRUCTIBLE
# (it satisfies its type's refinements) and P must be FALSE at it. Drop
# either and the construct is forgeable.

def refutes(kind):
    def b(z3):
        W = z3.DeclareSort('World')
        wf = z3.Function('wellformed', W, z3.BoolSort())     # type refinement
        P = z3.Function('P', W, z3.BoolSort())               # claimed property
        w = z3.Const('w', W)
        s = z3.Const('s', W)

        if kind == "valid":
            ax = [wf(w), z3.Not(P(w))]
            # the artefact's meaning: P does not hold universally
            return z3.Not(z3.ForAll([s], z3.Implies(wf(s), P(s)))), ax

        if kind == "witness_satisfies_P":
            # author supplies a witness that does NOT falsify P
            ax = [wf(w), P(w)]
            return z3.Not(z3.ForAll([s], z3.Implies(wf(s), P(s)))), ax

        if kind == "unconstructible_witness":
            # witness falsifies P but violates its own type refinement
            ax = [z3.Not(wf(w)), z3.Not(P(w))]
            return z3.Not(z3.ForAll([s], z3.Implies(wf(s), P(s)))), ax

        if kind == "forged_by_vacuity":
            # nothing is wellformed: the refutation is vacuous
            ax = [z3.ForAll([s], z3.Not(wf(s))), z3.Not(P(w))]
            return z3.Not(z3.ForAll([s], z3.Implies(wf(s), P(s)))), ax
    return b


# ═══════════════════════════════════════════ B. the Lean <-> hew seam
#
# hew declares the lemma STATEMENT and emits it canonically; the proof
# assistant must prove exactly that statement; CI compares hashes. The
# question is whether statement equality is what makes composition sound.

def seam(kind):
    def b(z3):
        St = z3.DeclareSort('State')
        # what hew's caller relies on, and what the assistant actually proved
        relied = z3.Function('hew_statement', St, z3.BoolSort())
        proved = z3.Function('lean_statement', St, z3.BoolSort())
        concl = z3.Function('caller_conclusion', St, z3.BoolSort())
        s = z3.Const('s', St)

        ax = [z3.ForAll([s], z3.Implies(relied(s), concl(s))),   # caller's proof
              z3.ForAll([s], proved(s))]                          # assistant's result

        if kind == "hash_equal":
            ax.append(z3.ForAll([s], relied(s) == proved(s)))
        elif kind == "hash_unchecked":
            pass                                                  # today's situation
        elif kind == "weaker_lemma":
            # assistant proved something strictly weaker than hew relies on
            ax.append(z3.ForAll([s], z3.Implies(relied(s), proved(s))))

        return z3.ForAll([s], concl(s)), ax
    return b


# ═══════════════════════════════════════════ C. JWT -> handler plumbing
#
# The claim in the review document: an effect `authority.store` carrying
# `requires grants_org(...)` catches the injected RBAC route. The reviewer
# says the precondition must be tied to the CALLER'S REAL AUTHORITY, which
# means the ACL has to be a value threaded from the token, not read from
# ambient context.

def plumbing(kind):
    def b(z3):
        Tok = z3.DeclareSort('Token')
        Acl = z3.DeclareSort('Acl')
        Ctx = z3.DeclareSort('Ctx')

        derive = z3.Function('acl_of_token', Tok, Acl)       # boundary derivation
        ambient = z3.Function('acl_from_context', Ctx, Acl)  # FromContext(ctx)
        grants = z3.Function('grants_org', Acl, z3.BoolSort())
        stored = z3.Function('stores_authority', Acl, z3.BoolSort())

        t = z3.Const('t', Tok)
        c = z3.Const('c', Ctx)
        a = z3.Const('a', Acl)

        # the effect's obligation, as declared
        ax = [z3.ForAll([a], z3.Implies(stored(a), grants(a)))]

        if kind == "ambient":
            # handler reads the ACL out of context; nothing ties it to the token
            return z3.ForAll([t, c], z3.Implies(stored(ambient(c)),
                                                grants(derive(t)))), ax

        if kind == "threaded":
            # the ACL is a parameter derived at the boundary and passed down
            return z3.ForAll([t], z3.Implies(stored(derive(t)),
                                             grants(derive(t)))), ax

        if kind == "threaded_chain":
            # handler -> validate -> AllowGroupMembershipAddition -> store,
            # each passing the same value; the top establishes it from the token
            mid = z3.Function('passed_through', Acl, Acl)
            ax.append(z3.ForAll([a], mid(a) == a))
            return z3.ForAll([t], z3.Implies(stored(mid(mid(derive(t)))),
                                             grants(derive(t)))), ax

        if kind == "injected_route":
            # the injected bulk-attach: guarded by PROJECT scope, stores authority
            proj = z3.Function('grants_proj_only', Acl, z3.BoolSort())
            ax.append(z3.ForAll([a], z3.Implies(proj(a), z3.Not(grants(a)))))
            return z3.ForAll([t], z3.Implies(z3.And(proj(derive(t)),
                                                    stored(derive(t))),
                                             z3.BoolVal(False))), ax
    return b


TESTS = [
    ("A valid refutation stands",            refutes("valid"),                 "PROVED"),
    ("A witness that satisfies P rejected",  refutes("witness_satisfies_P"),   "REFUTED"),
    ("A unconstructible witness rejected",   refutes("unconstructible_witness"), "REFUTED"),
    ("A vacuous refutation rejected",        refutes("forged_by_vacuity"),     "REFUTED"),
    ("B seam unchecked: composition fails",  seam("hash_unchecked"),           "REFUTED"),
    ("B weaker lemma: composition fails",    seam("weaker_lemma"),             "REFUTED"),
    ("B statement hashes equal: sound",      seam("hash_equal"),               "PROVED"),
    ("C ambient context: not tied to token", plumbing("ambient"),              "REFUTED"),
    ("C threaded capability: sound",         plumbing("threaded"),             "PROVED"),
    ("C threaded through a chain: sound",    plumbing("threaded_chain"),       "PROVED"),
    ("C injected route rejected",            plumbing("injected_route"),       "PROVED"),
]

if __name__ == "__main__":
    print(f"{'check':<42}{'got':<9}{'exp':<9}{'ok':<4}{'cost':>9}  stable")
    print("-" * 86)
    bad = 0
    for name, build, expect in TESTS:
        raw = guarded(probe(build), secs=300)
        try:
            d = json.loads(raw)
        except Exception:
            print(f"{name:<42}{raw}")
            bad += 1
            continue
        ok = "yes" if d["v"] == expect else "NO"
        if ok == "NO":
            bad += 1
        cost = f"{d['cost']:,}" if d['cost'] and d['cost'] > 0 else "-"
        print(f"{name:<42}{d['v']:<9}{expect:<9}{ok:<4}{cost:>9}  "
              f"{'yes' if d['stable'] else 'NO'}")
    print(f"\nmismatches: {bad}")
