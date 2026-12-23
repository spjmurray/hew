"""hew — the prover. One rule, and the solver behind it.

**Every operation is a call with a contract, and a contract covers every
exit.** Executing a call owes its precondition, replaces whatever it may
write, and assumes its postcondition on that path. Everything else here
is a signature for that rule:

| construct | requires | writes | leaves behind |
|---|---|---|---|
| `f(x)` | its `requires`; a measure, if recursive | `&mut` places | `ensures`, or a variant and its `when` |
| `eff.op(x)` | its `requires` | nothing | a value of its type |
| `a + b` | the result fits the width | nothing | the result |
| `a / b` | `b != 0`, and it fits | nothing | the result |
| `xs[i]` | `i < len(xs)` | nothing | the element |
| `the x in xs :: P` | exactly one | nothing | that one |
| `T { .. }`, `T(x)`, a variant | T's `where` | nothing | the value |
| `p.f = v` | the `where` of every type on the path | `p` | nothing |
| `while` | its invariant; a measure if it goes round | what its body writes | the invariant, and the guard false |
| `within` | nothing | what its body writes, if it fires | either arm |

A `fact` is transparent: its contract is its body, proved well defined
once at its declaration and unfolded at each use.

There is one executor. Specifications and bodies go through the same
code, so a construct cannot mean two things. It runs forwards, carrying a
`State`: what each name holds, and the PATH — what is known because
execution got here. Assumptions live on the path and nowhere else, so a
fact cannot leak out of the branch that established it. The only global
facts are DEFINITIONS, which are true in every program.

It fails closed. What cannot be expressed is UNMODELLED, never proved.

Every query is bounded by solver steps rather than wall clock, seeds are
pinned, and the query is hashed, so a proof can be re-checked.
"""
from __future__ import annotations
import hashlib
from contextlib import contextmanager
from dataclasses import dataclass, replace
from typing import Any, Optional

import hewtype as T
from hewast import (Lit, Name, Bin, Un, Call, FieldGet, Index, RecordLit,
                    Quant, Let, Try, Raise, Match, If, Block, While, Assign,
                    Return, Within, Range)

RLIMIT = 2_000_000
SMOKE_RLIMIT = 200_000
SEED = 0
MAX_UNFOLD = 8

# A proof snapshot, when one is in use (hewcache.Snapshot). Set by the
# driver; None means every query is run.
SNAPSHOT = None


class Unmodelled(Exception):
    """This cannot be expressed. It is NOT proved."""


class Diverged(Exception):
    """No normal exit from here: every path raised."""


@dataclass
class Result:
    kind: str                      # PROVED | REFUTED | UNKNOWN | UNMODELLED
    detail: str = ""
    query: str = ""
    cost: int = -1

    @property
    def digest(self):
        return hashlib.sha256(self.query.encode()).hexdigest()[:16] \
            if self.query else ""


@dataclass
class Obligation:
    kind: str
    owner: str
    line: int
    note: str = ""
    result: Optional[Result] = None


@dataclass(frozen=True)
class Val:
    """A term and the hew type it has. `lit` is set for an integer
       literal, which has no width until it is used."""
    term: Any
    ty: Any
    lit: Optional[int] = None


@dataclass(frozen=True)
class State:
    """What the names hold, and what is known because we are here."""
    env: dict
    path: tuple = ()
    entry: Optional[dict] = None    # what `old` names
    shadow: tuple = ()              # bindings to restore on leaving a scope

    def know(self, *facts):
        return replace(self, path=self.path + facts)

    def set(self, name, val):
        return replace(self, env={**self.env, name: val})

    def bind(self, name, val):
        return replace(self, env={**self.env, name: val},
                       shadow=self.shadow + ((name, self.env.get(name)),))

    def unwind(self, depth):
        """Leave a scope: its bindings go, its assignments stay."""
        if len(self.shadow) == depth:
            return self
        env = dict(self.env)
        for name, prev in reversed(self.shadow[depth:]):
            if prev is None:
                env.pop(name, None)
            else:
                env[name] = prev
        return replace(self, env=env, shadow=self.shadow[:depth])


@dataclass(frozen=True)
class Exit:
    """A raise on its way out, with the state it leaves behind."""
    variant: str
    payload: dict
    state: State
    line: int


@dataclass(frozen=True)
class Contract:
    """What a call needs to know. A function and an effect operation both
       have one, and the call rule does not ask which it was given."""
    name: str
    params: tuple                   # (name, type)
    ret: Any
    requires: tuple = ()
    ensures: tuple = ()
    fails: tuple = ()
    decreases: Any = None


# ── sorts ───────────────────────────────────────────────────────────────

class Encoder:
    """hew types as solver sorts. Records and sums are datatypes, so a
       write is a functional update and no heap is needed. Lists, sets and
       strings are opaque, with functions over them."""

    def __init__(self, checker):
        import z3
        self.z3 = z3
        self.c = checker
        self.tc = checker.tc
        self.sorts = {}
        self.datatypes = {}
        self.ufs = {}
        self._build_datatypes()

    def _build_datatypes(self):
        z3 = self.z3
        names = [n for n, d in self.c.types.items()
                 if d.kind in ("record", "sum")]
        if not names:
            return
        decls = {n: z3.Datatype(n) for n in names}
        for n in names:
            d = self.c.types[n]
            if d.kind == "record":
                decls[n].declare(f"mk_{n}", *[
                    (f"{n}_{f.name}",
                     self._sort_ref(self.tc.field_ty.get((n, f.name)), decls))
                    for f in d.fields])
            else:
                for vn, _ in d.variants:
                    decls[n].declare(vn, *[
                        (f"{vn}_{i}", self._sort_ref(ty, decls))
                        for i, ty in enumerate(self.tc.variant_payload[vn])])
        for n, dt in zip(names, z3.CreateDatatypes(*decls.values())):
            self.datatypes[n] = self.sorts[n] = dt

    def _sort_ref(self, ty, pending):
        if ty is None:
            raise Unmodelled("a type that did not resolve")
        ty = T.underlying(T.strip(ty), self.c.types)
        if isinstance(ty, T.Named) and ty.name in pending:
            return pending[ty.name]
        return self.sort(ty)

    def sort(self, ty):
        z3 = self.z3
        if ty is None:
            raise Unmodelled("no type")
        ty = T.underlying(T.strip(ty), self.c.types)
        if ty is T.INT_LIT:
            return z3.BitVecSort(32)
        if isinstance(ty, T.Prim):
            if ty.name == "bool":
                return z3.BoolSort()
            if ty.name in T.INTS:
                return z3.BitVecSort(T.INTS[ty.name])
            return self._opaque("String")
        if isinstance(ty, T.App):
            return self._opaque(str(ty))
        if ty.name in self.sorts:
            return self.sorts[ty.name]
        raise Unmodelled(f"type {ty}")

    def _opaque(self, name):
        key = f"sort::{name}"
        if key not in self.sorts:
            self.sorts[key] = self.z3.DeclareSort(name)
        return self.sorts[key]

    def uf(self, name, args, ret):
        key = (name, tuple(map(str, args)), str(ret))
        if key not in self.ufs:
            self.ufs[key] = self.z3.Function(name, *args, ret)
        return self.ufs[key]


# ── the executor ────────────────────────────────────────────────────────

class Engine:
    def __init__(self, checker):
        self.e = Encoder(checker)
        self.z3 = self.e.z3
        self.c = checker
        self.tc = checker.tc
        self.types = checker.types
        self.sccs = checker.sccs()
        self.begin("", 0)

    def begin(self, owner, line, me=None):
        """Start a declaration. Everything it owes collects here."""
        self.owner, self.line, self.me = owner, line, me
        self.owed = []              # (kind, line, note, assertions, goal)
        self.defs = []              # true in every program
        self.def_ids = set()
        self.raised = []            # exits not yet handled
        self.bound = []             # quantified variables in scope
        self.choices = {}           # what each `the` names
        self.m0 = None              # this function's measure, on entry
        self.muted = 0
        self.in_spec = 0
        self.unfolding = 0
        self.n = 0

    # ── owing and knowing
    def owe(self, st, goal, kind, line, note=""):
        """Owe `goal` here, and know it from here on."""
        if not self.muted:
            self.owed.append((kind, line, note,
                              tuple(self.defs) + st.path, goal))
        return st

    def cannot(self, kind, line, why):
        if not self.muted:
            self.owed.append((kind, line, why, None, None))

    @contextmanager
    def quietly(self):
        """Evaluate something whose well-definedness is owed elsewhere:
           a clause is proved well defined where it is declared."""
        self.muted += 1
        try:
            yield
        finally:
            self.muted -= 1

    def define(self, f):
        """A fact true in every program. Closed over the quantified
           variables in scope, because it is global."""
        if self.bound:
            f = self.z3.ForAll(list(self.bound), f)
        if f.get_id() not in self.def_ids:
            self.def_ids.add(f.get_id())
            self.defs.append(f)

    def fresh(self, base, sort):
        """An unknown. Under a quantifier it may depend on the variable,
           so it is a function of it; a constant there would claim one
           value served for all of them."""
        self.n += 1
        name = f"{base}!{self.n}"
        if self.bound:
            return self.z3.Function(name, *[b.sort() for b in self.bound],
                                    sort)(*self.bound)
        return self.z3.Const(name, sort)

    def unknown(self, base, ty, st):
        """A value about which only its type is known."""
        v = Val(self.fresh(base, self.e.sort(ty)), concrete(T.strip(ty)))
        return v, self.typed(v, st)

    # ── clauses
    def clause(self, node, env, st, entry=None):
        """A specification, evaluated in `env` on this path. Returns its
           truth, and the path with anything its evaluation taught us."""
        self.in_spec += 1
        try:
            v, s = self.run(node, State(env, st.path, entry))
            return v.term, replace(st, path=s.path)
        except Diverged:
            raise Unmodelled("a specification that does not return")
        finally:
            self.in_spec -= 1

    def owe_clause(self, node, env, st, kind, line, note, entry=None,
                   declared=True):
        """Owe a clause. `declared` means it was proved well defined where
           it was written, so only its truth is owed here."""
        try:
            if declared:
                with self.quietly():
                    p, s = self.clause(node, env, st, entry)
            else:
                p, s = self.clause(node, env, st, entry)
        except Unmodelled as u:
            self.cannot(kind, line, str(u))
            return st
        self.owe(s, p, kind, line, note)
        return s.know(p)

    def know_clause(self, node, env, st, entry=None):
        """Assume a clause. One that cannot be expressed is not assumed."""
        try:
            with self.quietly():
                p, s = self.clause(node, env, st, entry)
        except Unmodelled:
            return st
        return s.know(p)

    # ── types: `where` is owed at construction and known ever after
    def where_env(self, d, term):
        env = {"this": Val(term, T.Named(d.name))}
        if d.kind == "record":
            dt = self.e.datatypes[d.name]
            for f in d.fields:
                env[f.name] = Val(getattr(dt, f"{d.name}_{f.name}")(term),
                                  self.tc.field_ty[(d.name, f.name)])
        return env

    def refines(self, ty):
        """The declaration this type names, looking through plain
           aliases, and the type it refines if there is one."""
        ty = T.unalias(T.strip(ty), self.types) if ty is not None else None
        d = self.types.get(ty.name) if isinstance(ty, T.Named) else None
        base = T._alias_base(d) if d is not None and d.kind == "alias" \
            and d.base is not None else None
        return d, base

    def construct(self, ty, term, st, line):
        """A value of this type is being made here, so its `where` is
           owed. A write is this too: it makes a new value of the type."""
        d, base = self.refines(ty)
        if d is None:
            return st
        if base is not None:
            st = self.construct(base, term, st, line)
        env = self.where_env(d, term)
        for w in d.where:
            st = self.owe_clause(w, env, st, f"{d.name} refinement", line,
                                 show(w))
        return st

    def typed(self, v, st, depth=0):
        """What a value's type says about it."""
        d, base = self.refines(v.ty)
        if d is None or depth > 4:
            return st
        if base is not None:
            st = self.typed(Val(v.term, base), st, depth + 1)
        env = self.where_env(d, v.term)
        for w in d.where:
            st = self.know_clause(w, env, st)
        if d.kind == "record":
            for f in d.fields:
                st = self.typed(env[f.name], st, depth + 1)
        return st

    # ── numbers
    def num(self, ty):
        """(width, signed). A literal not yet given a width is carried in
           64 signed bits, which holds any it could be used at."""
        rep = T.underlying(T.strip(ty), self.types)
        if rep is T.INT_LIT:
            return 64, True
        if isinstance(rep, T.Prim) and rep.name in T.INTS:
            return T.INTS[rep.name], rep.name in T.SIGNED
        return None

    def extend(self, term, signed, w):
        d = w - term.size()
        if d == 0:
            return term
        return self.z3.SignExt(d, term) if signed \
            else self.z3.ZeroExt(d, term)

    def coerce(self, v, ty, st, line):
        """Use a value at a type. Widening is free; anything else owes
           that the value fits."""
        if v is None:
            raise Unmodelled("no value here")
        z3, ty = self.z3, concrete(T.strip(ty))
        want = self.num(ty)
        if want is None:
            if v.term.sort() != self.e.sort(ty):
                raise Unmodelled(f"a {v.ty} used as a {ty}")
            return Val(v.term, ty)
        w, signed = want
        if v.lit is not None:
            lo, hi = limits(w, signed)
            if not lo <= v.lit <= hi:
                self.owe(st, z3.BoolVal(False), "overflow", line,
                         f"{v.lit} fits {ty}")
            return Val(z3.BitVecVal(v.lit, w), ty, v.lit)
        have = self.num(v.ty)
        if have is None:
            raise Unmodelled(f"a {v.ty} used as a {ty}")
        vw, vs = have
        if (vw, vs) == want or (vw < w and (vs == signed or not vs)):
            return Val(self.extend(v.term, vs, w), ty)
        wide = max(w, vw) + 1
        big = self.extend(v.term, vs, wide)
        lo, hi = limits(w, signed)
        self.owe(st, z3.And(big >= z3.BitVecVal(lo, wide),
                            big <= z3.BitVecVal(hi, wide)),
                 "overflow", line, f"the value fits {ty}")
        return Val(z3.Extract(w - 1, 0, big), ty)

    def pair(self, a, b):
        """Two numbers in one width that holds both exactly, and whether
           to read it as signed."""
        z3 = self.z3
        if a.lit is not None and b.lit is None:
            y, x, s = self.pair(b, a)
            return x, y, s
        aw, as_ = self.num(a.ty)
        if b.lit is not None:
            lo, hi = limits(aw, as_)
            if lo <= b.lit <= hi:
                return a.term, z3.BitVecVal(b.lit, aw), as_
            w = max(aw, b.lit.bit_length()) + 2
            return self.extend(a.term, as_, w), z3.BitVecVal(b.lit, w), True
        bw, bs = self.num(b.ty)
        w = max(aw, bw) + (as_ != bs)
        return (self.extend(a.term, as_, w), self.extend(b.term, bs, w),
                as_ or bs)

    def less(self, a, b, strict=True):
        x, y, signed = self.pair(a, b)
        if signed:
            return x < y if strict else x <= y
        return (self.z3.ULT if strict else self.z3.ULE)(x, y)

    # ── places
    def write(self, place, val, st, line):
        """`place = val`. The one way state changes, whoever does it: an
           assignment, or a call handing back a `&mut` argument."""
        root, steps = base_path(place)
        if root is None or root not in st.env:
            raise Unmodelled("a write to something that is not a place")
        new, st = self.rebuild(st.env[root], steps, val, st, line)
        return st.set(root, new)

    def rebuild(self, cur, steps, val, st, line):
        if not steps:
            return self.coerce(val, cur.ty, st, line), st
        z3 = self.z3
        (kind, head), rest = steps[0], steps[1:]
        rep = T.underlying(T.strip(cur.ty), self.types)
        if kind == "i":
            old, ix, st = self.element(cur, head, st, line)
            inner, st = self.rebuild(old, rest, val, st, line)
            at, ln, _ = self.listy(rep)
            out = self.e.uf(f"store!{rep}", [cur.term.sort(), ix.sort(),
                                             inner.term.sort()],
                            cur.term.sort())(cur.term, ix, inner.term)
            j = z3.Const("j!st", ix.sort())
            self.define(ln(out) == ln(cur.term))
            self.define(z3.Implies(z3.ULT(ix, ln(cur.term)),
                                   at(out, ix) == inner.term))
            self.define(z3.ForAll([j], z3.Implies(
                j != ix, at(out, j) == at(cur.term, j))))
        else:
            if not isinstance(rep, T.Named) or \
                    (rep.name, head) not in self.tc.field_ty:
                raise Unmodelled(f"a field write on {rep}")
            dt, d = self.e.datatypes[rep.name], self.types[rep.name]
            args = []
            for f in d.fields:
                here = Val(getattr(dt, f"{rep.name}_{f.name}")(cur.term),
                           self.tc.field_ty[(rep.name, f.name)])
                if f.name == head:
                    here, st = self.rebuild(here, rest, val, st, line)
                args.append(here.term)
            out = getattr(dt, f"mk_{rep.name}")(*args)
        return Val(out, cur.ty), self.construct(cur.ty, out, st, line)

    # ── lists
    def listy(self, rep):
        """at, len and membership for a list or set type."""
        if not (isinstance(rep, T.App) and rep.name in ("list", "set")):
            raise Unmodelled(f"{rep} as a collection")
        z3, s, el = self.z3, self.e.sort(rep), self.e.sort(rep.args[0])
        return (self.e.uf(f"at!{rep}", [s, z3.BitVecSort(32)], el),
                self.e.uf(f"len!{rep}", [s], z3.BitVecSort(32)),
                self.e.uf(f"member!{rep}", [el, s], z3.BoolSort()))

    def element(self, xs, key, st, line):
        """`xs[i]`, which requires `i < len(xs)`."""
        rep = T.underlying(T.strip(xs.ty), self.types)
        at, ln, mem = self.listy(rep)
        if rep.name != "list":
            raise Unmodelled(f"indexing a {rep}")
        ix, st = self.run(key, st)
        ix = self.coerce(ix, T.U32, st, line).term
        ok = self.z3.ULT(ix, ln(xs.term))
        self.owe(st, ok, "index in range", line, "the index is in the list")
        el = Val(at(xs.term, ix), rep.args[0])
        if not self.bound:
            st = self.typed(el, st.know(ok, mem(el.term, xs.term)))
        return el, ix, st

    # ── joining paths
    def merge(self, c, a, b, base):
        """Two outcomes of a choice, as one state. What each path knew it
           still knows, under the condition that selects it."""
        z3, k = self.z3, len(base.path)
        (va, sa), (vb, sb) = a, b
        path = base.path
        for cond, s in ((c, sa), (z3.Not(c), sb)):
            facts = [f for f in s.path[k:] if not f.eq(cond)]
            if facts:
                path += (z3.Implies(cond, conj(z3, facts)),)
        env = {}
        for nm, x in sa.env.items():
            if nm in sb.env:
                env[nm] = self.choose(c, x, sb.env[nm], sa, sb)
        return self.choose(c, va, vb, sa, sb), \
            replace(base, env=env, path=path)

    def choose(self, c, a, b, sa, sb):
        if a is None or b is None:
            return None
        if a.term.eq(b.term):
            return a
        z3 = self.z3
        na, nb = self.num(a.ty), self.num(b.ty)
        ty = a.ty
        if na and nb:
            la, lb = a.lit is not None, b.lit is not None
            if la and lb:
                return Val(z3.If(c, z3.BitVecVal(a.lit, 64),
                                 z3.BitVecVal(b.lit, 64)), T.INT_LIT)
            if a.ty != b.ty:
                ty = T.unify_num(*[T.underlying(T.strip(t), self.types)
                                   for t in (a.ty, b.ty)])
                if ty is T.INT_LIT:
                    ty = T.U32
            a, b = self.coerce(a, ty, sa, self.line), \
                self.coerce(b, ty, sb, self.line)
        if a.term.sort() != b.term.sort():
            raise Unmodelled(f"a {a.ty} or a {b.ty}")
        return Val(z3.If(c, a.term, b.term), ty)

    def branch(self, node, st, want):
        """One arm. None if it never returns normally."""
        try:
            return self.run(node, st, want)
        except Diverged:
            return None

    def join(self, outs, base):
        """Any number of alternatives, each with the condition selecting
           it. The conditions are exhaustive, so the last needs none."""
        outs = [(c, o) for c, o in outs if o is not None]
        if not outs:
            raise Diverged()
        _, acc = outs[-1]
        for c, o in reversed(outs[:-1]):
            acc = self.merge(c, o, acc, base)
        return acc

    # ── the call rule
    def invoke(self, k, args, nodes, st, line):
        """Owe the precondition. Replace what it may write. Assume what it
           promises, separately at each way out."""
        if self.in_spec:
            raise Unmodelled(f"{k.name} in a specification")
        env = {p: self.coerce(a, ty, st, line)
               for (p, ty), a in zip(k.params, args)}
        for r in k.requires:
            st = self.owe_clause(r, env, st, "call precondition", line,
                                 f"{self.owner} calls {k.name}: {show(r)}")
        if k.decreases is not None and self.m0 is not None \
                and k.name in self.sccs.get(self.owner, ()):
            with self.quietly():
                m = self.measure(k.decreases, env, st)
            self.falls(m, self.m0, st, "recursive measure falls", line,
                       f"{self.owner} calls {k.name}")

        def leave(st):
            """The callee's frame after the call, and the caller's state
               with everything lent handed back."""
            after = dict(env)
            for (p, ty), node in zip(k.params, nodes):
                if isinstance(ty, T.Ref) and ty.mut:
                    after[p], st = self.unknown(f"{p}!post", ty, st)
                    if base_path(node)[0] is not None:
                        st = self.write(node, after[p], st, line)
            return after, st

        for fv in k.fails:
            after, s = leave(st)
            payload = {}
            for f in fv.payload:
                payload[f.name], s = self.unknown(
                    f.name, T.resolve(f.ty, self.types, "", []), s)
            if fv.when is not None:
                s = self.know_clause(fv.when, {**after, **payload}, s)
            self.raised.append(Exit(fv.name, payload, s, line))

        after, st = leave(st)
        out = None
        if k.ret is not None:
            out, st = self.unknown(f"{k.name}!ret", k.ret, st)
            after["result"] = out
        for e in k.ensures:
            st = self.know_clause(e, after, st, env)
        return out, st

    def contract(self, fn):
        ps, ret = self.tc.fn_sig[fn.name]
        return Contract(fn.name, tuple(zip([p.name for p in fn.params], ps)),
                        ret, tuple(fn.requires), tuple(fn.ensures),
                        tuple(fn.fails), fn.decreases)

    def op_contract(self, name):
        eff, op = name.split(".", 1)
        o = next(o for o in self.c.effects[eff].ops if o.name == op)
        ps, ret = self.tc.fn_sig[name]
        return Contract(name, tuple(zip([p.name for p in o.params], ps)),
                        ret, tuple(o.requires))

    def measure(self, node, env, st, entry=None):
        self.in_spec += 1
        try:
            return self.run(node, State(env, st.path, entry))[0]
        finally:
            self.in_spec -= 1

    def falls(self, now, was, st, kind, line, note):
        goal = self.less(now, was)
        if self.num(now.ty)[1] and now.lit is None:
            goal = self.z3.And(goal, now.term >= 0)
        self.owe(st, goal, kind, line, note)

    # ── execution
    def run(self, n, st, want=None):
        """Execute `n`. Returns its value and the state after it. `want`
           is the type its context expects, which only a literal needs."""
        rule = getattr(self, "x_" + type(n).__name__, None)
        if rule is None:
            raise Unmodelled(type(n).__name__)
        return rule(n, st, want)

    def x_Lit(self, n, st, want):
        if isinstance(n.value, bool):
            return Val(self.z3.BoolVal(n.value), T.BOOL), st
        if isinstance(n.value, int):
            v = Val(self.z3.BitVecVal(n.value, 64), T.INT_LIT, n.value)
            if want is not None and self.num(want):
                v = self.coerce(v, T.underlying(T.strip(want), self.types),
                                st, n.line)
            return v, st
        return Val(self.e.uf(f"str!{n.value}", [], self.e.sort(T.STR))(),
                   T.STR), st

    def x_Name(self, n, st, want):
        if n.id in st.env:
            return st.env[n.id], st
        if n.id in self.c.variant_owner:
            return self.variant(n.id, [], st, n.line)
        raise Unmodelled(f"free name {n.id}")

    def x_Return(self, n, st, want):
        return self.run(n.e, st, want)

    def x_Un(self, n, st, want):
        v, st = self.run(n.e, st, want if n.op == "-" else None)
        if n.op == "!":
            return Val(self.z3.Not(v.term), T.BOOL), st
        if v.lit is not None:
            return Val(self.z3.BitVecVal(-v.lit, 64), T.INT_LIT, -v.lit), st
        w, signed = self.num(v.ty)
        self.owe(st, v.term != (1 << (w - 1)) if signed else v.term == 0,
                 "overflow", n.line, "`-` stays inside its width")
        return Val(-v.term, T.underlying(T.strip(v.ty), self.types)), st

    def x_Bin(self, n, st, want):
        z3, op = self.z3, n.op
        if op in ("&&", "||", "==>"):
            # The right operand runs only if the left lets it, so it runs
            # on a path that knows so.
            a, st = self.run(n.l, st)
            go = z3.Not(a.term) if op == "||" else a.term
            r = self.branch(n.r, st.know(go), None)
            skip = Val(z3.BoolVal(op != "&&"), T.BOOL)
            if r is None:
                return skip, st.know(z3.Not(go))
            join = {"&&": z3.And, "||": z3.Or, "==>": z3.Implies}[op]
            _, out = self.merge(go, r, (skip, st.know(z3.Not(go))), st)
            return Val(join(a.term, r[0].term), T.BOOL), out
        a, st = self.run(n.l, st)
        b, st = self.run(n.r, st)
        if a is None or b is None:
            raise Unmodelled(f"`{op}` on something with no value")
        if op == "in":
            rep = T.underlying(T.strip(b.ty), self.types)
            _, _, mem = self.listy(rep)
            a = self.coerce(a, rep.args[0], st, n.line)
            return Val(mem(a.term, b.term), T.BOOL), st
        if not (self.num(a.ty) and self.num(b.ty)):
            if op not in ("==", "!=") or a.term.sort() != b.term.sort():
                raise Unmodelled(f"`{op}` on {a.ty} and {b.ty}")
            eq = a.term == b.term
            return Val(eq if op == "==" else z3.Not(eq), T.BOOL), st
        if op in ("==", "!="):
            x, y, _ = self.pair(a, b)
            return Val(x == y if op == "==" else x != y, T.BOOL), st
        if op in ("<", "<=", ">", ">="):
            x, y = (a, b) if op[0] == "<" else (b, a)
            return Val(self.less(x, y, len(op) == 1), T.BOOL), st
        return self.arith(op, a, b, st, n.line), st

    def arith(self, op, a, b, st, line):
        """The result is the exact one, and it fits: that is what the
           operation requires. Division also requires a divisor."""
        z3 = self.z3
        ty = T.unify_num(*[T.underlying(T.strip(v.ty), self.types)
                           for v in (a, b)])
        if ty is T.INT_LIT:
            ty = T.U32
        w, signed = self.num(ty)
        for v in (a, b):
            if v.ty is not T.INT_LIT and self.num(v.ty)[1] != signed:
                raise Unmodelled(f"`{op}` on mixed signs")
        x = self.coerce(a, ty, st, line).term
        y = self.coerce(b, ty, st, line).term
        if op in ("/", "%"):
            self.owe(st, y != 0, "division", line, "the divisor is not zero")
        fits = {
            ("+", False): lambda: [z3.BVAddNoOverflow(x, y, False)],
            ("-", False): lambda: [z3.BVSubNoUnderflow(x, y, False)],
            ("*", False): lambda: [z3.BVMulNoOverflow(x, y, False)],
            ("+", True): lambda: [z3.BVAddNoOverflow(x, y, True),
                                  z3.BVAddNoUnderflow(x, y)],
            ("-", True): lambda: [z3.BVSubNoOverflow(x, y),
                                  z3.BVSubNoUnderflow(x, y, True)],
            ("*", True): lambda: [z3.BVMulNoOverflow(x, y, True),
                                  z3.BVMulNoUnderflow(x, y)],
            ("/", True): lambda: [z3.BVSDivNoOverflow(x, y)],
        }.get((op, signed))
        if fits is not None:
            self.owe(st, conj(z3, fits()), "overflow", line,
                     f"`{op}` stays inside {ty}")
        ops = {"+": lambda: x + y, "-": lambda: x - y, "*": lambda: x * y,
               "/": lambda: x / y if signed else z3.UDiv(x, y),
               "%": lambda: z3.SRem(x, y) if signed else z3.URem(x, y),
               "&": lambda: x & y, "|": lambda: x | y, "^": lambda: x ^ y}
        if op not in ops:
            raise Unmodelled(f"operator {op}")
        return Val(ops[op](), ty)

    def x_FieldGet(self, n, st, want):
        o, st = self.run(n.obj, st)
        rep = T.underlying(T.strip(o.ty), self.types) if o else None
        if not isinstance(rep, T.Named) or \
                (rep.name, n.name) not in self.tc.field_ty:
            raise Unmodelled(f"field {n.name} on {rep}")
        acc = getattr(self.e.datatypes[rep.name], f"{rep.name}_{n.name}")
        return Val(acc(o.term), self.tc.field_ty[(rep.name, n.name)]), st

    def x_Index(self, n, st, want):
        xs, st = self.run(n.obj, st)
        el, _, st = self.element(xs, n.key, st, n.line)
        return el, st

    def x_RecordLit(self, n, st, want):
        d = self.types.get(n.ty)
        if d is None or d.kind != "record":
            raise Unmodelled(f"record {n.ty}")
        got = {}
        for f, node in n.fields:
            ty = self.tc.field_ty[(n.ty, f)]
            v, st = self.run(node, st, ty)
            got[f] = self.coerce(v, ty, st, n.line).term
        if len(got) != len(d.fields):
            raise Unmodelled(f"{n.ty} built short")
        out = getattr(self.e.datatypes[n.ty], f"mk_{n.ty}")(
            *[got[f.name] for f in d.fields])
        ty = T.Named(n.ty)
        return Val(out, ty), self.construct(ty, out, st, n.line)

    def variant(self, name, args, st, line):
        owner = self.c.variant_owner[name]
        make = getattr(self.e.datatypes[owner], name)
        want = self.tc.variant_payload[name]
        if len(args) != len(want):
            raise Unmodelled(f"variant {name}")
        out = make(*[self.coerce(a, t, st, line).term
                     for a, t in zip(args, want)]) if args else make
        if self.types[owner].where and args:
            raise Unmodelled(f"the `where` on {owner}")
        ty = T.Named(owner)
        return Val(out, ty), self.construct(ty, out, st, line)

    def x_Match(self, n, st, want):
        v, st = self.run(n.scrut, st)
        rep = T.underlying(T.strip(v.ty), self.types)
        dt = self.e.datatypes.get(getattr(rep, "name", None))
        if dt is None or self.types[rep.name].kind != "sum":
            raise Unmodelled(f"match on {rep}")
        outs, seen, depth = [], [], len(st.shadow)
        for vn, binds, body in n.arms:
            c = self.z3.Not(self.z3.Or(*seen)) if vn == "_" and seen else \
                self.z3.BoolVal(True) if vn == "_" else \
                getattr(dt, f"is_{vn}")(v.term)
            seen.append(c)
            s = st.know(c)
            for i, b in enumerate(binds or []):
                slot, nm = b if isinstance(b, tuple) else (f"_{i}", b)
                i = int(slot[1:])
                x = Val(getattr(dt, f"{vn}_{i}")(v.term),
                        self.tc.variant_payload[vn][i])
                s = self.typed(x, s.bind(nm, x))
            outs.append((c, self.scoped(body, s, depth, want)))
        return self.join(outs, st)

    def scoped(self, node, st, depth, want=None):
        """One arm, whose binders end with it on every way out."""
        k = len(self.raised)
        try:
            r = self.branch(node, st, want)
        finally:
            self.raised[k:] = [replace(x, state=x.state.unwind(depth))
                               for x in self.raised[k:]]
        return r and (r[0], r[1].unwind(depth))

    def x_If(self, n, st, want):
        c, st = self.run(n.cond, st)
        no = self.z3.Not(c.term)
        return self.join([
            (c.term, self.branch(n.then, st.know(c.term), want)),
            (no, self.branch(n.els, st.know(no), want)
             if n.els is not None else (None, st.know(no)))], st)

    def x_Block(self, n, st, want):
        def go(st):
            v = None
            for i, s in enumerate(n.stmts):
                v, st = self.run(s, st,
                                 want if i == len(n.stmts) - 1 else None)
            return v, st
        depth, k = len(st.shadow), len(self.raised)
        try:
            v, st = go(st)
        finally:
            self.raised[k:] = [replace(x, state=x.state.unwind(depth))
                               for x in self.raised[k:]]
        return v, st.unwind(depth)

    def x_Let(self, n, st, want):
        ty = T.resolve(n.ty, self.types, "", []) if n.ty is not None else None
        if n.handler is None:
            v, st = self.run(n.value, st, ty)
        else:
            v, st = self.handled(n, st, ty)
        if v is None:
            if n.name == "_":
                return None, st
            raise Unmodelled(f"{n.name} is bound to no value")
        if ty is not None:
            v = self.coerce(v, ty, st, n.line)
        return v, st.bind(n.name, v)

    def handled(self, n, st, want):
        """`f(x) else { E => .. }`. Each raise that arrives here goes on
           in its own arm, from the state the raise left behind."""
        arms = {vn: (binds, body) for vn, binds, body in n.handler}
        outer, self.raised = self.raised, []
        depth = len(st.shadow)
        try:
            outs = [(self.z3.BoolVal(True), self.branch(n.value, st, want))]
        finally:
            mine, self.raised = self.raised, outer
        for x in mine:
            if x.variant not in arms:
                self.raised.append(x)
                continue
            binds, body = arms[x.variant]
            s = x.state
            for b in binds or []:
                key, nm = b if isinstance(b, tuple) else (b, b)
                if key not in x.payload:
                    raise Unmodelled(f"{x.variant} carries no {key}")
                s = s.bind(nm, x.payload[key])
            outs.append((None, self.scoped(body, s, depth, want)))
        # Which way it went is the callee's business, not ours.
        return self.join([(self.fresh("exit", self.z3.BoolSort()), o)
                          for _, o in outs], st)

    def x_Raise(self, n, st, want):
        payload = {}
        fv = next((f for f in self.me.fails if f.name == n.variant), None) \
            if self.me else None
        tys = {f.name: T.resolve(f.ty, self.types, "", [])
               for f in fv.payload} if fv else {}
        for f, node in n.payload:
            v, st = self.run(node, st, tys.get(f))
            payload[f] = self.coerce(v, tys[f], st, n.line) if f in tys else v
        if self.in_spec:
            raise Unmodelled("a raise in a specification")
        self.raised.append(Exit(n.variant, payload, st, n.line))
        raise Diverged()

    def x_Assign(self, n, st, want):
        root, steps = base_path(n.target)
        cur = st.env.get(root)
        ty = cur.ty if cur is not None and not steps else None
        v, st = self.run(n.value, st, ty)
        return v, self.write(n.target, v, st, n.line)

    def havoc(self, nodes, st):
        """Everything these may write is now unknown but for its type."""
        for nm in sorted(writes(nodes, self)):
            if nm in st.env:
                v, st = self.unknown(nm, st.env[nm].ty, st)
                st = st.set(nm, v)
        return st

    def x_While(self, n, st, want):
        """A recursive function whose contract is its invariant."""
        me = f"in {self.owner}"
        for inv in n.invariants:
            st = self.owe_clause(inv, st.env, st, "loop invariant on entry",
                                 n.line, f"{me}: {show(inv)}", st.entry,
                                 declared=False)
        top = self.havoc([n.cond, n.body], st)
        for inv in n.invariants:
            top = self.know_clause(inv, top.env, top, top.entry)
        c, top = self.run(n.cond, top)
        out = top.know(self.z3.Not(c.term))
        body = top.know(c.term)
        m0 = self.measure(n.decreases, body.env, body, body.entry) \
            if n.decreases is not None else None
        try:
            _, end = self.run(n.body, body)
        except Diverged:
            return None, out                    # never goes round again
        for inv in n.invariants:
            end = self.owe_clause(inv, end.env, end,
                                  "loop invariant preserved", n.line,
                                  f"{me}: {show(inv)}", end.entry,
                                  declared=False)
        if m0 is not None:
            # Owed on a back-edge, and there is one only if the guard
            # still holds. A pass that ends the loop owes nothing.
            keep = list(self.raised)
            with self.quietly():
                again, end = self.run(n.cond, end)
                end = end.know(again.term)
                m1 = self.measure(n.decreases, end.env, end, end.entry)
            self.raised = keep
            self.falls(m1, m0, end, "loop measure falls", n.line, me)
        return None, out

    def x_Within(self, n, st, want):
        """The budget may run out at any safepoint, so the fallback starts
           from whatever the body had written by then."""
        ms, st = self.run(n.ms, st)
        self.coerce(ms, T.U32, st, n.line)
        fired = self.fresh("budget!exhausted", self.z3.BoolSort())
        no = self.z3.Not(fired)
        return self.join([
            (no, self.branch(n.body, st.know(no), want)),
            (fired, self.branch(n.els, self.havoc([n.body], st.know(fired)),
                                want))], st)

    # ── calls
    def x_Call(self, n, st, want):
        if isinstance(n.fn, FieldGet) and isinstance(n.fn.obj, Name):
            name = f"{n.fn.obj.id}.{n.fn.name}"
            if name not in self.c.op_of:
                raise Unmodelled(f"no operation {name}")
            k = self.op_contract(name)
            args, st = self.args(n.args, [t for _, t in k.params], st)
            return self.invoke(k, args, n.args, st, n.line)
        if not isinstance(n.fn, Name):
            raise Unmodelled("an indirect call")
        name = n.fn.id
        if name == "old":
            if st.entry is None:
                raise Unmodelled("`old` where there is no entry state")
            v, s = self.run(n.args[0],
                            replace(st, env={**st.env, **st.entry}))
            return v, replace(st, path=s.path)
        if name in ("__list", "set"):
            return self.literal(name, n, st, want)
        builtin = getattr(self, "b_" + name, None)
        if builtin is not None:
            args, st = self.args(n.args, [None] * len(n.args), st)
            return builtin(n, args, st), st
        if name in self.c.variant_owner:
            args, st = self.args(n.args, self.tc.variant_payload[name], st)
            return self.variant(name, args, st, n.line)
        if name in self.types:
            ty = T.Named(name)
            v, st = self.run(n.args[0], st, ty)
            v = self.coerce(v, ty, st, n.line)
            return v, self.construct(ty, v.term, st, n.line)
        fn = self.c.fns.get(name)
        if fn is None:
            raise Unmodelled(f"undeclared {name}")
        k = self.contract(fn)
        args, st = self.args(n.args, [t for _, t in k.params], st)
        if fn.is_fact:
            return self.unfold(fn, k, args, st, n.line)
        return self.invoke(k, args, n.args, st, n.line)

    def args(self, nodes, tys, st):
        out = []
        for node, ty in zip(nodes, tys):
            v, st = self.run(node, st, ty)
            if v is None:
                raise Unmodelled("an argument with no value")
            out.append(v)
        return out, st

    def unfold(self, fn, k, args, st, line):
        """A fact is its own contract. Total and acyclic, so unfolding
           ends; proved well defined at its declaration, so nothing is
           owed again here."""
        if self.unfolding >= MAX_UNFOLD:
            raise Unmodelled(f"facts nested deeper than {MAX_UNFOLD}")
        env = {p: self.coerce(a, ty, st, line)
               for (p, ty), a in zip(k.params, args)}
        self.unfolding += 1
        self.in_spec += 1
        try:
            with self.quietly():
                v, s = self.run(fn.body, State(env, st.path), k.ret)
                v = self.coerce(v, k.ret, s, line)
        finally:
            self.unfolding -= 1
            self.in_spec -= 1
        return v, replace(st, path=s.path)

    def literal(self, kind, n, st, want):
        """A list or set written out: exactly these, in this order."""
        z3 = self.z3
        rep = T.underlying(T.strip(want), self.types) if want else None
        ety = rep.args[0] if isinstance(rep, T.App) else None
        args, st = self.args(n.args, [ety] * len(n.args), st)
        if ety is None:
            ety = next((a.ty for a in args if a.ty is not T.INT_LIT),
                       T.U32 if args else None)
            if ety is None:
                raise Unmodelled("an empty collection of unknown type")
        rep = T.App("list" if kind == "__list" else "set",
                    (T.strip(ety),))
        args = [self.coerce(a, ety, st, n.line).term for a in args]
        out = self.fresh("lit", self.e.sort(rep))
        at, ln, mem = self.listy(rep)
        y = z3.Const("y!lit", self.e.sort(ety))
        self.define(z3.ForAll([y], mem(y, out) ==
                              z3.Or(*[y == a for a in args])))
        if kind == "__list":
            self.define(ln(out) == len(args))
            for i, a in enumerate(args):
                self.define(at(out, z3.BitVecVal(i, 32)) == a)
        return Val(out, rep), st

    # ── builtins: each one's contract, in a line or two
    def b_len(self, n, a, st):
        rep = T.underlying(T.strip(a[0].ty), self.types)
        if rep == T.STR:
            return Val(self.e.uf("len!string", [a[0].term.sort()],
                                 self.z3.BitVecSort(32))(a[0].term), T.U32)
        return Val(self.listy(rep)[1](a[0].term), T.U32)

    def b_empty(self, n, a, st):
        return Val(self.b_len(n, a, st).term == 0, T.BOOL)

    def b_append(self, n, a, st):
        z3 = self.z3
        rep = T.underlying(T.strip(a[0].ty), self.types)
        _, ln, mem = self.listy(rep)
        xs, x = a[0].term, self.coerce(a[1], rep.args[0], st, n.line).term
        out = self.e.uf(f"append!{rep}", [xs.sort(), x.sort()],
                        xs.sort())(xs, x)
        y = z3.Const("y!app", x.sort())
        self.define(z3.Implies(z3.ULT(ln(xs), 0xFFFFFFFF),
                               ln(out) == ln(xs) + 1))
        self.define(z3.ForAll([y], mem(y, out) == z3.Or(mem(y, xs), y == x)))
        return Val(out, rep)

    def b_pair(self, n, a, st):
        a = [self.coerce(v, concrete(T.strip(v.ty)), st, n.line) for v in a]
        ty = T.App("tuple", tuple(v.ty for v in a))
        return Val(self.e.uf(f"mk!{ty}", [v.term.sort() for v in a],
                             self.e.sort(ty))(*[v.term for v in a]), ty)

    b_triple = b_pair

    def shift(self, n, a, st):
        """Total: past the end of a u32 there is nothing left."""
        z3 = self.z3
        x = self.coerce(a[0], T.U32, st, n.line).term
        w, signed = self.num(a[1].ty)
        b = z3.BitVecVal(a[1].lit, 64) if a[1].lit is not None else a[1].term
        far = z3.UGE(b, z3.BitVecVal(32, b.size()))
        b = z3.Extract(31, 0, b) if b.size() > 32 \
            else self.extend(b, False, 32)
        return x, b, far

    def b_shl(self, n, a, st):
        x, b, far = self.shift(n, a, st)
        return Val(self.z3.If(far, self.z3.BitVecVal(0, 32), x << b), T.U32)

    def b_shr(self, n, a, st):
        x, b, far = self.shift(n, a, st)
        return Val(self.z3.If(far, self.z3.BitVecVal(0, 32),
                              self.z3.LShR(x, b)), T.U32)

    def b_min(self, n, a, st):
        if len(a) != 2:
            raise Unmodelled("min and max take two")
        return self.choose(self.less(a[0], a[1], False), a[0], a[1], st, st)

    def b_max(self, n, a, st):
        if len(a) != 2:
            raise Unmodelled("min and max take two")
        return self.choose(self.less(a[1], a[0], False), a[0], a[1], st, st)

    def b_abs(self, n, a, st):
        v = self.coerce(a[0], concrete(a[0].ty), st, n.line)
        w, signed = self.num(v.ty)
        if not signed:
            return v
        self.owe(st, v.term != (1 << (w - 1)), "overflow", n.line,
                 "`abs` stays inside its width")
        return Val(self.z3.If(v.term >= 0, v.term, -v.term), v.ty)

    def b_popcount(self, n, a, st):
        v = self.coerce(a[0], concrete(a[0].ty), st, n.line).term
        # Its definition: the sum of the bits. An uninterpreted function
        # with a bound on it could not prove anything the corpus says.
        z3, sums = self.z3, []
        for i in range(v.size()):
            sums.append(z3.ZeroExt(31, z3.Extract(i, i, v)))
        while len(sums) > 1:
            sums = [z3.Sum(*sums[i:i + 2]) for i in range(0, len(sums), 2)]
        return Val(sums[0], T.U32)

    # ── quantifiers
    def x_Quant(self, n, st, want):
        z3 = self.z3
        if n.over_type:
            raise Unmodelled("quantifying over a type")
        if n.kind == "count":
            raise Unmodelled("`count` needs cardinality")
        if isinstance(n.src, Range):
            if n.kind not in ("all", "any"):
                raise Unmodelled(f"`{n.kind}` over a range")
            lo, st = self.run(n.src.lo, st)
            hi, st = self.run(n.src.hi, st)
            ty = concrete(T.unify_num(*[
                T.underlying(T.strip(x.ty), self.types) for x in (lo, hi)]))
            lo, hi = (self.coerce(x, ty, st, n.line) for x in (lo, hi))

            def inside(v):
                x = Val(v, ty)
                return z3.And(self.less(lo, x, False), self.less(x, hi))
        else:
            xs, st = self.run(n.src, st)
            rep = T.underlying(T.strip(xs.ty), self.types)
            _, _, mem = self.listy(rep)
            ty = rep.args[0]

            def inside(v):
                return mem(v, xs.term)

        # Named by position, not by a counter, so the same quantifier is
        # the same term wherever it is written.
        sort = self.e.sort(ty)
        v = z3.Const(f"{n.var}@{len(self.bound)}", sort)
        self.bound.append(v)
        try:
            p, s = self.run(n.pred, State({**st.env, n.var: Val(v, ty)},
                                          st.path + (inside(v),), st.entry))
        finally:
            self.bound.pop()
        p = p.term
        learned = s.path[len(st.path) + 1:]
        if learned:
            st = st.know(z3.ForAll([v], z3.Implies(inside(v),
                                                   conj(z3, learned))))
        if n.kind == "all":
            return Val(z3.ForAll([v], z3.Implies(inside(v), p)), T.BOOL), st
        some = z3.Exists([v], z3.And(inside(v), p))
        if n.kind == "any":
            return Val(some, T.BOOL), st

        o = z3.Const(f"{n.var}@{len(self.bound)}'", sort)
        at_o = z3.And(inside(o), z3.substitute(p, (v, o)))
        if n.kind == "one":
            return Val(z3.Exists([v], z3.And(
                inside(v), p, z3.ForAll([o], z3.Implies(at_o, o == v)))),
                T.BOOL), st
        self.owe(st, some, "`the` names something", n.line, show(n))
        self.owe(st, z3.ForAll([v, o], z3.Implies(
            z3.And(inside(v), p, at_o), v == o)),
            "`the` names one thing", n.line, show(n))
        # A definition: IF something matches, this is such a thing.
        # Otherwise it says nothing, so it is safe to be global.
        key = some.get_id()
        if key not in self.choices:
            w = self.fresh(f"the!{n.var}", sort)
            self.choices[key] = (some, w)
            self.define(z3.Implies(some, z3.And(
                inside(w), z3.substitute(p, (v, w)))))
        return Val(self.choices[key][1], ty), st


# ── small things ────────────────────────────────────────────────────────

def concrete(ty):
    """A literal's type, once it has to be one."""
    return T.U32 if ty is T.INT_LIT else ty


def limits(w, signed):
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed \
        else (0, (1 << w) - 1)


def conj(z3, fs):
    fs = list(fs)
    return fs[0] if len(fs) == 1 else z3.And(*fs)


def show(n):
    from hewrun import show as s
    return s(n)


def base_path(n):
    """A place as (root name, [("f", field) | ("i", index)]), or
       (None, []) if it is not one."""
    steps = []
    while isinstance(n, (FieldGet, Index)):
        steps.append(("f", n.name) if isinstance(n, FieldGet)
                     else ("i", n.key))
        n = n.obj
    if not isinstance(n, Name):
        return None, []
    return n.id, steps[::-1]


def writes(nodes, g):
    """Every name these may write: by assignment, or by lending it."""
    from hewrun import walk
    out = set()
    for node in nodes:
        for n in walk(node):
            if isinstance(n, Assign):
                out.add(base_path(n.target)[0])
            elif isinstance(n, Call) and isinstance(n.fn, Name):
                ps, _ = g.tc.fn_sig.get(n.fn.id, ((), None))
                for t, a in zip(ps, n.args):
                    if isinstance(t, T.Ref) and t.mut:
                        out.add(base_path(a)[0])
    return out - {None}


# ── the solver ──────────────────────────────────────────────────────────

def solver(z3, rlimit, facts):
    """A solver holding these facts, in a context of its own. A verdict is
       then a function of the question; in a shared context it also
       depended on what had been asked before, so a snapshot hit on one
       query could change the answer to the next."""
    z3.set_param("smt.random_seed", SEED)
    z3.set_param("sat.random_seed", SEED)
    ctx = z3.Context()
    s = z3.Solver(ctx=ctx)
    s.set("rlimit", rlimit)
    s.set("random_seed", SEED)
    s.add(*[f.translate(ctx) for f in facts])
    return s


def discharge(z3, facts, goal):
    """One query, bounded by step count and pinned, hashed so the proof is
       an artefact someone else can re-check."""
    s = solver(z3, RLIMIT, tuple(facts) + (z3.Not(goal),))
    query = "\n".join(sorted(str(h) for h in s.assertions()))
    digest = hashlib.sha256(query.encode()).hexdigest()[:16]
    if SNAPSHOT is not None:
        hit = SNAPSHOT.get(digest)
        if hit is not None:
            return Result(hit[0], {
                "PROVED": "from snapshot",
                "REFUTED": "from snapshot; --no-cache for the counterexample",
                "UNKNOWN": "from snapshot; did not finish at this budget",
            }[hit[0]], query, int(hit[1]))
    r = s.check()
    try:
        cost = int(s.statistics().get_key_value("rlimit count"))
    except Exception:
        cost = -1
    if r == z3.unsat:
        out = Result("PROVED", "", query, cost)
    elif r == z3.sat:
        out = Result("REFUTED", str(s.model())[:160], query, cost)
    else:
        out = Result("UNKNOWN", str(s.reason_unknown())[:80], query, cost)
    if SNAPSHOT is not None:
        SNAPSHOT.put(digest, out.kind, cost)
    return out


def satisfiable(z3, facts, rlimit=RLIMIT):
    return str(solver(z3, rlimit, facts).check())                       # sat | unsat | unknown


# ── declarations ────────────────────────────────────────────────────────

def verify(checker, only=None):
    """Every obligation in the program, with a verdict for each."""
    g = Engine(checker)
    out = []
    for name, d in sorted(checker.types.items()):
        if not only and (d.where or d.linear):
            out += guarded(g, f"type {name}", d.line, None,
                           lambda: verify_type(g, d))
    for name, fn in sorted(checker.fns.items()):
        if not only or name in only:
            out += guarded(g, name, fn.line, fn, lambda: verify_fn(g, fn))
    return out


def guarded(g, owner, line, fn, go):
    """Run one declaration and settle what it owes. If it cannot be
       expressed that is itself recorded, beside whatever was."""
    g.begin(owner, line, fn)
    z3 = g.z3
    try:
        extra = go()
    except (Unmodelled, z3.Z3Exception) as u:
        g.muted = 0
        g.cannot("body satisfies its contract", line,
                 str(u) or type(u).__name__)
        extra = []
    done, seen = [], set()
    for kind, ln, note, facts, goal in g.owed:
        if goal is None:
            done.append(Obligation(kind, owner, ln, note,
                                   Result("UNMODELLED", note)))
            continue
        key = (kind, ln, goal.get_id(), tuple(f.get_id() for f in facts))
        if key not in seen:
            seen.add(key)
            done.append(Obligation(kind, owner, ln, note,
                                   discharge(z3, facts, goal)))
    if any(o.result.kind == "REFUTED" for o in done):
        # Something false was owed and then relied on; that explains a
        # contradiction, and it is already reported.
        extra = [o for o in extra if o.kind != "the exit is reachable"]
    return extra + done


def verdict(kind, owner, line, note, sat):
    return Obligation(kind, owner, line, note, Result(
        {"sat": "PROVED", "unsat": "REFUTED"}.get(sat, "UNKNOWN")))


def verify_type(g, d):
    """A `where` is well defined, and a discharge can always be called:
       the runtime calls it on the way out, so nobody else can owe its
       precondition."""
    v = Val(g.fresh("this", g.e.sort(T.Named(d.name))), T.Named(d.name))
    st = State({})
    env = g.where_env(d, v.term)
    for w in d.where:
        try:
            p, st = g.clause(w, env, st)
            st = st.know(p)
        except Unmodelled as u:
            g.cannot(f"{d.name} refinement", d.line, str(u))
    fn = g.c.fns.get(d.discharge) if d.linear else None
    if fn is not None and fn.params:
        for r in fn.requires:
            g.owe_clause(r, {fn.params[0].name: v}, g.typed(v, st),
                         "discharge precondition", d.line,
                         f"{d.name} is discharged by {fn.name}")
    return []


def verify_fn(g, fn):
    z3, owner, line, extra = g.z3, fn.name, fn.line, []
    ps, ret = g.tc.fn_sig[fn.name]
    st, env = State({}), {}
    for p, ty in zip(fn.params, ps):
        env[p.name], st = g.unknown(p.name, ty, st)
    st = State(env, st.path, env)

    # The precondition is well defined, and something satisfies it.
    for r in fn.requires:
        try:
            p, st = g.clause(r, env, st)
            st = st.know(p)
        except Unmodelled as u:
            g.cannot("precondition consistent", line, str(u))
            return extra
    if fn.requires:
        extra.append(verdict(
            "precondition consistent", owner, line,
            "a precondition that cannot hold makes everything below it "
            "vacuous", satisfiable(z3, tuple(g.defs) + st.path)))

    # Every variant can happen.
    for fv in fn.fails:
        if fv.when is None:
            continue
        s, e = st, dict(env)
        for f in fv.payload:
            e[f.name], s = g.unknown(
                f.name, T.resolve(f.ty, g.types, "", []), s)
        try:
            p, s = g.clause(fv.when, e, s)
        except Unmodelled as u:
            g.cannot(f"variant {fv.name} reachable", fv.line, str(u))
            continue
        extra.append(verdict(
            f"variant {fv.name} reachable", owner, fv.line,
            "an unreachable error variant is a claim nothing can make",
            satisfiable(z3, tuple(g.defs) + s.path + (p,))))

    # Every postcondition says something: it is not true of any two
    # states whatever.
    muts = [p.name for p, ty in zip(fn.params, ps)
            if isinstance(ty, T.Ref) and ty.mut]
    loose = {p: Val(g.fresh(f"{p}!any", v.term.sort()), v.ty)
             for p, v in env.items() if p in muts}
    exit_env = {**env, **loose}
    if ret is not None:
        exit_env["result"] = Val(g.fresh("result", g.e.sort(ret)),
                                 concrete(ret))
    after = st
    for e in fn.ensures:
        try:
            if fn.body is None:         # nobody else will prove it defined
                p, after = g.clause(e, exit_env, after, env)
                after = after.know(p)
            else:
                with g.quietly():
                    p, _ = g.clause(e, exit_env, State({}), env)
        except Unmodelled as u:
            g.cannot("postcondition non-trivial", line, str(u))
            continue
        r = discharge(z3, tuple(g.defs), p)
        extra.append(Obligation(
            "postcondition non-trivial", owner, line,
            "an `ensures` that is a tautology claims nothing",
            Result("REFUTED" if r.kind == "PROVED" else "PROVED",
                   "it is a tautology" if r.kind == "PROVED" else "",
                   r.query, r.cost)))
    if fn.body is None:
        return extra

    if fn.decreases is not None:
        g.m0 = g.measure(fn.decreases, env, st)

    # The body, and its contract at every way out.
    def leaving(s):
        """What a clause sees at an exit. A parameter names what the
           caller passed; a `&mut` one names what is there now."""
        return {p: s.env[p] if p in muts else v for p, v in env.items()}

    body = st
    if fn.is_fact:
        g.in_spec += 1
    try:
        v, end = g.run(fn.body, body, ret)
    except Diverged:
        v = end = None
    if fn.is_fact:
        g.in_spec -= 1
    if end is not None:
        if v is None:
            v, end = g.unknown("result", ret, end)
        v = g.coerce(v, ret, end, line)
        if satisfiable(z3, tuple(g.defs) + end.path, SMOKE_RLIMIT) == "unsat":
            extra.append(verdict(
                "the exit is reachable", owner, line,
                "what this function relies on contradicts itself, so "
                "everything below it is vacuous", "unsat"))
        for e in fn.ensures:
            end = g.owe_clause(e, {**leaving(end), "result": v}, end,
                               "body satisfies its contract", line, show(e),
                               env, declared=False)
    for x in g.raised:
        fv = next((f for f in fn.fails if f.name == x.variant), None)
        if fv is not None and fv.when is not None:
            g.owe_clause(fv.when, {**leaving(x.state), **x.payload}, x.state,
                         "raise satisfies its `when`", x.line,
                         f"{x.variant} when {show(fv.when)}")
    return extra


def implies(checker, fn, hyps, goals):
    """Does one set of clauses imply another, for every value of this
       function's parameters? What the variance law asks."""
    if not goals:
        return "PROVED", ""
    g = Engine(checker)
    g.begin(fn.name, fn.line, fn)
    try:
        ps, ret = g.tc.fn_sig[fn.name]
        env, entry, st = {}, {}, State({})
        for p, ty in zip(fn.params, ps):
            env[p.name], st = g.unknown(p.name, ty, st)
            entry[p.name] = env[p.name]
            if isinstance(ty, T.Ref) and ty.mut:
                entry[p.name], st = g.unknown(f"{p.name}!old", ty, st)
        if ret is not None:
            env["result"], st = g.unknown("result", ret, st)
        ts = []
        for nodes in (hyps, goals):
            for n in nodes:
                with g.quietly():
                    p, st = g.clause(n, env, st, entry)
                ts.append(p)
        k = len(hyps)
        r = discharge(g.z3, tuple(g.defs) + st.path + tuple(ts[:k]),
                      conj(g.z3, ts[k:]))
        return r.kind, r.detail
    except (Unmodelled, g.z3.Z3Exception) as u:
        return "UNMODELLED", str(u)
