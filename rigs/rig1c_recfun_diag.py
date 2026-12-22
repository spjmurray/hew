from runner import guarded
def V(r,z3): return "PROVED" if r==z3.unsat else ("REFUTED" if r==z3.sat else "UNKNOWN")

def recfun(body_kind, k):
    def f():
        import z3
        s=z3.Int('s'); n=z3.Int('n')
        p=z3.RecFunction('p', z3.IntSort(), z3.IntSort())
        if body_kind=="max_const":      b=z3.If(n<=0,0, z3.If(p(n-1)>=s, p(n-1), s))
        elif body_kind=="max_arith":    b=z3.If(n<=0,0, z3.If(p(n-1)>=s+0*n, p(n-1), s+0*n))
        elif body_kind=="no_max":       b=z3.If(n<=0,0, p(n-1)+s)
        elif body_kind=="max_two_recs": b=z3.If(n<=0,0, z3.If(p(n-1)>=p(n-1)+s, p(n-1), p(n-1)+s))
        z3.RecAddDefinition(p,[n],b)
        sol=z3.Solver(); sol.set("timeout",5000); sol.add(s>0); sol.add(z3.Not(p(k)>=0))
        return V(sol.check(),z3)
    return f

def axiom(k, depth):
    """Same recurrence as an explicit uninterpreted fn + unfolding axioms."""
    def f():
        import z3
        s=z3.Int('s'); n=z3.Int('n')
        p=z3.Function('p', z3.IntSort(), z3.IntSort())
        sol=z3.Solver(); sol.set("timeout",5000); sol.add(s>0)
        sol.add(p(0)==0)
        sol.add(z3.ForAll([n], z3.Implies(n>0, p(n)==z3.If(p(n-1)>=s,p(n-1),s))))
        sol.add(z3.Not(p(k)==s))
        return V(sol.check(),z3)
    return f

for bk in ("max_const","max_arith","no_max","max_two_recs"):
    print(f"  recfun body={bk:<14} trivial goal p(1)>=0: {guarded(recfun(bk,1),secs=12)}")
for k in (1,3,10,100):
    print(f"  explicit-axiom encoding, p({k})==s: {guarded(axiom(k,0),secs=12)}")
