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
| anything on a float | nothing | nothing | a value of its type |
| `the x in xs :: P` | exactly one | nothing | that one |
| `T { .. }`, `T(x)`, a variant | T's `where` | nothing | the value |
| `p.f = v` | the `where` of every type on the path | `p` | nothing |
| `while` | its invariant; a measure if it goes round | what its body writes | the invariant, and the guard false |
| a task | nothing | nothing | its answer, or its `else` |
| a call on what is held | its `requires`, of any such value | what else it is lent | its `ensures` |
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
import multiprocessing
import os
from contextlib import contextmanager
from dataclasses import dataclass, replace
from typing import Any, Optional

import operator

import hewtype as T
from hewcache import Sight
from hewnum import Bits, Integers, NeedsBits, limits
from hewast import (Lit, Name, Bin, Un, Call, FieldGet, Index, RecordLit,
                    Quant, Let, Try, Raise, Match, If, Block, While, Assign,
                    Return, Within, Task, Hold, Serve, Range)

RLIMIT = 2_000_000
SMOKE_RLIMIT = 200_000
CROWD = 12
SEED = 0
# A search that has gone wrong stays wrong, and the same question can be
# nothing to another. So what the first leaves unanswered is asked again of a
# plainer one, from each of these.
AGAIN = (0, 1, 2)
AGAIN_RLIMIT = 1_000_000
MAX_UNFOLD = 8
NOTHING = frozenset()


class Unmodelled(Exception):
    """This cannot be expressed. It is NOT proved."""


class Diverged(Exception):
    """No normal exit from here: every path raised."""


@dataclass
class Result:
    kind: str                      # PROVED | REFUTED | UNKNOWN | UNMODELLED
    detail: str = ""
    digest: str = ""               # of the whole query, so it can be re-asked
    cost: int = -1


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

    def __init__(self, checker, numbers=Integers):
        import z3
        self.z3 = z3
        # A context of its own. Solver types are known by name, so in a
        # shared one a second program's `Cell`, or this one's rendered the
        # other way, silently replaced the first, and what had been said
        # of the first became a contradiction.
        self.ctx = z3.Context()
        self.num = numbers(z3, self.ctx)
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
        # The `!` keeps a record called `Int` from being z3's own.
        decls = {n: z3.Datatype(f"{n}!", self.ctx) for n in names}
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
            return self.num.sort(32, False)
        if isinstance(ty, T.Prim):
            if ty.name == "bool":
                return z3.BoolSort(self.ctx)
            if ty.name in T.INTS:
                return self.num.sort(T.INTS[ty.name], ty.name in T.SIGNED)
            return self._opaque("String")
        if isinstance(ty, T.App):
            return self._opaque(str(ty))
        if ty.name in self.sorts:
            return self.sorts[ty.name]
        raise Unmodelled(f"type {ty}")

    def _opaque(self, name):
        key = f"sort::{name}"
        if key not in self.sorts:
            self.sorts[key] = self.z3.DeclareSort(f"{name}!", self.ctx)
        return self.sorts[key]

    def uf(self, name, args, ret):
        key = (name, tuple(map(str, args)), str(ret))
        if key not in self.ufs:
            self.ufs[key] = self.z3.Function(name, *args, ret)
        return self.ufs[key]


# ── the executor ────────────────────────────────────────────────────────

class Engine:
    def __init__(self, checker, numbers=Integers):
        self.e = Encoder(checker, numbers)
        self.ctx = self.e.ctx
        self.u32 = self.e.sort(T.U32)
        self.z3 = self.e.z3
        # From here on the program is seen only through this, which notes
        # what each proof depended on.
        self.c = self.tc = self.e.c = self.e.tc = Sight(checker)
        self.e.datatypes = self.c.sorts(self.e.datatypes)
        self.types = self.c.types
        self.sccs = self.c.sccs
        self.written = True         # whether to hash each query
        self.begin("", 0)

    def begin(self, owner, line, me=None):
        """Start a declaration. Everything it owes collects here."""
        self.owner, self.line, self.me = owner, line, me
        self.owed = []              # (kind, line, note, assertions, goal)
        self.defs = []              # true in every program
        self.def_ids = set()
        self.parts = {}             # values taken apart: see `where_env`
        self.ranges = {}            # and what `ranged` says of them
        self.restated = set()       # what a merge said again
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
        k = d.name, id(term)
        if k not in self.parts:
            # The term is held, so that its id stays its own.
            self.parts[k] = term, self.parts_of(d, term)
        return dict(self.parts[k][1])

    def parts_of(self, d, term):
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
        """What a value's type says about it: that it is one, and that
           its `where` holds."""
        if depth == 0:
            st = self.ranged(v, st)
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
    #
    # A number is computed exactly and then owes that it fits. `exact` and
    # `fit` are the way out of a type and the way back in.
    def num(self, ty):
        """(width, signed), or None if it is not a number. A literal not
           yet given a type is held in one that any other fits inside."""
        rep = T.underlying(T.strip(ty), self.types)
        if rep is T.INT_LIT:
            return 66, True
        if isinstance(rep, T.Prim) and rep.name in T.INTS:
            return T.INTS[rep.name], rep.name in T.SIGNED
        return None

    def exact(self, v):
        """The integer this value is."""
        if v.lit is not None:
            return self.e.num.const(v.lit)
        return self.e.num.load(v.term, *self.num(v.ty))

    def fit(self, x, ty, st, line, note):
        """Give an integer a type, which requires that it fits."""
        w, signed = self.num(ty)
        self.owe(st, self.e.num.within(x, *limits(w, signed)), "overflow",
                 line, note)
        return Val(self.e.num.store(x, w, signed), ty)

    def literal(self, n):
        return Val(self.e.num.store(self.e.num.const(n), *self.num(T.INT_LIT)),
                   T.INT_LIT, n)

    def ranged(self, v, st, depth=0):
        """That a value is one its type can hold, `where` aside. Every
           number in it is within its width."""
        k = v.ty, id(v.term), depth
        if k not in self.ranges:
            # The term is held, so that its id stays its own.
            self.ranges[k] = v.term, tuple(self.ranges_of(v, depth))
        return st.know(*self.ranges[k][1])

    def ranges_of(self, v, depth):
        k = self.num(v.ty)
        if k is not None:
            fact = self.e.num.in_type(v.term, *k)
            return () if fact is None else (fact,)
        rep = T.underlying(T.strip(v.ty), self.types)
        d = self.types.get(getattr(rep, "name", None))
        if d is None or d.kind != "record" or depth > 4:
            return ()
        env = self.where_env(d, v.term)
        return [x for f in d.fields
                for x in self.ranged(env[f.name], State({}), depth + 1).path]

    def coerce(self, v, ty, st, line):
        """Use a value at a type. Free if every value of its own type fits."""
        if v is None:
            raise Unmodelled("no value here")
        ty = concrete(T.strip(ty))
        want, have = self.num(ty), self.num(v.ty)
        if want is None or have is None:
            if (want is None) != (have is None) \
                    or v.term.sort() != self.e.sort(ty):
                raise Unmodelled(f"a {v.ty} used as a {ty}")
            return Val(v.term, ty)
        if want == have:
            return Val(v.term, ty)
        lo, hi = limits(*want)
        a, b = (v.lit, v.lit) if v.lit is not None else limits(*have)
        x = self.exact(v)
        if lo <= a and b <= hi:
            return Val(self.e.num.store(x, *want), ty, v.lit)
        return self.fit(x, ty, st, line, f"the value fits {ty}")

    def compare(self, op, a, b):
        fields = T.key_fields(T.strip(a.ty), self.types)
        if fields:
            return self.compare_records(op, a, b, [f for f, _ in fields])
        return self.e.num.compare(op, self.exact(a), self.exact(b))

    def compare_records(self, op, a, b, names):
        """The first field that differs says which is less."""
        z3 = self.z3
        if op in (operator.eq, operator.ne):
            return op(a.term, b.term)
        if op in (operator.gt, operator.le):
            a, b = b, a                     # a > b is b < a, and a <= b its denial
        d = self.types[T.underlying(T.strip(a.ty), self.types).name]
        x, y = self.where_env(d, a.term), self.where_env(d, b.term)
        less = None
        for f in reversed(names):
            here = self.compare(operator.lt, x[f], y[f])
            less = here if less is None else z3.Or(here, z3.And(
                self.compare(operator.eq, x[f], y[f]), less))
        return less if op in (operator.lt, operator.gt) else z3.Not(less)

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
            if isinstance(rep, T.App) and rep.name in T.MAPS:
                out = self.stored(rep, cur.term, ix, inner.term)
                return Val(out, cur.ty), \
                    self.construct(cur.ty, out, st, line)
            at, ln, _ = self.listy(rep)
            out = self.e.uf(f"store!{rep}", [cur.term.sort(), ix.sort(),
                                             inner.term.sort()],
                            cur.term.sort())(cur.term, ix, inner.term)
            j = z3.Const("j!st", ix.sort())
            self.define(ln(out) == ln(cur.term))
            self.define(z3.Implies(self.below(ix, ln(cur.term)),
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
        return (self.e.uf(f"at!{rep}", [s, self.u32], el),
                self.e.uf(f"len!{rep}", [s], self.u32),
                self.e.uf(f"member!{rep}", [el, s], z3.BoolSort(self.ctx)))

    def below(self, i, n):
        return self.compare(operator.lt, Val(i, T.U32), Val(n, T.U32))

    def length(self, term):
        """A length is a u32, of any list whatever."""
        fact = self.e.num.in_type(term, 32, False)
        if fact is not None:
            self.define(fact)
        return term

    def element(self, xs, key, st, line):
        """`xs[i]`, which requires `i < len(xs)`, or `m[k]`, which requires
           that `k` is a key of it."""
        rep = T.underlying(T.strip(xs.ty), self.types)
        if isinstance(rep, T.App) and rep.name in T.MAPS:
            k, st = self.run(key, st)
            k = self.coerce(k, rep.args[0], st, line).term
            ok = self.held(rep, xs.term, k)
            self.owe(st, ok, "key in map", line, "the key is in the map")
            el = Val(self.z3.Select(self.mapped(rep)[1](xs.term), k),
                     rep.args[1])
            return el, k, self.typed(el, st.know(ok))
        at, ln, mem = self.listy(rep)
        if rep.name != "list":
            raise Unmodelled(f"indexing a {rep}")
        ix, st = self.run(key, st)
        ix = self.coerce(ix, T.U32, st, line).term
        ok = self.below(ix, self.length(ln(xs.term)))
        self.owe(st, ok, "index in range", line, "the index is in the list")
        el = Val(at(xs.term, ix), rep.args[0])
        return el, ix, self.typed(el, st.know(ok, mem(el.term, xs.term)))

    # ── maps
    #
    # A map, to the solver, is which keys it has and what is at each, both
    # arrays, and how many there are. The arrays are the solver's own, so what
    # `keep` and `forget` do to them is said without a quantifier.
    def mapped(self, rep):
        """Which keys, what is at each, and how many."""
        z3, m = self.z3, self.e.sort(rep)
        k, v = map(self.e.sort, rep.args)
        return (self.e.uf(f"keys!{rep}", [m],
                          z3.ArraySort(k, z3.BoolSort(self.ctx))),
                self.e.uf(f"vals!{rep}", [m], z3.ArraySort(k, v)),
                self.e.uf(f"len!{rep}", [m], self.u32))

    def size(self, rep, m):
        """How many keys, which `keep` never lets past what it has room
           for."""
        n = self.length(self.mapped(rep)[2](m))
        self.define(self.compare(operator.le, Val(n, T.U32),
                                 self.literal(T.MOST_KEYS)))
        return n

    def held(self, rep, m, k):
        """Is `k` a key of `m`? If so, `m` is not empty."""
        out = self.z3.Select(self.mapped(rep)[0](m), k)
        self.define(self.z3.Implies(out, self.some(self.size(rep, m))))
        return out

    def some(self, n):
        return self.compare(operator.gt, Val(n, T.U32), self.literal(0))

    def one_more(self, big, small):
        num = self.e.num
        return num.compare(
            operator.eq, self.exact(Val(self.length(big), T.U32)),
            num.exact("+", self.exact(Val(self.length(small), T.U32)),
                      num.const(1)))

    def order(self, rep, m):
        """The keys of `m`, in the order `keys` has them. Those of an
           `ordered` depend on which they are and nothing else. Those of a
           `map` are in slots, and where each is depends on how it got there."""
        ks = self.e.sort(T.App("list", (rep.args[0],)))
        if rep.name == "ordered":
            m = self.mapped(rep)[0](m)
        return self.e.uf(f"order!{rep}", [m.sort()], ks)(m)

    def stored(self, rep, m, k, v):
        """`m` with another value at `k`, which is a key of it."""
        has, vals, ln = self.mapped(rep)
        out = self.e.uf(f"store!{rep}", [m.sort(), k.sort(), v.sort()],
                        m.sort())(m, k, v)
        self.define(has(out) == has(m))
        self.define(vals(out) == self.z3.Store(vals(m), k, v))
        self.define(ln(out) == ln(m))
        self.define(self.order(rep, out) == self.order(rep, m))
        return out

    def map_of(self, a):
        rep = T.underlying(T.strip(a.ty), self.types)
        if not (isinstance(rep, T.App) and rep.name in T.MAPS):
            raise Unmodelled(f"{rep} as a map")
        return rep, a.term

    def empty_map(self, rep):
        z3 = self.z3
        has = self.mapped(rep)[0]
        out = self.e.uf(f"empty!{rep}", [], self.e.sort(rep))()
        self.define(has(out) == z3.K(self.e.sort(rep.args[0]),
                                     z3.BoolVal(False, self.ctx)))
        self.define(z3.Not(self.some(self.size(rep, out))))
        return Val(out, rep)

    def b_has(self, n, a, st):
        rep, m = self.map_of(a[0])
        k = self.coerce(a[1], rep.args[0], st, n.line).term
        return Val(self.held(rep, m, k), T.BOOL)

    def b_keep(self, n, a, st):
        z3 = self.z3
        rep, m = self.map_of(a[0])
        has, vals, ln = self.mapped(rep)
        k, v = (self.coerce(x, ty, st, n.line).term
                for x, ty in zip(a[1:], rep.args))
        old = self.held(rep, m, k)
        room = z3.Or(old, self.compare(
            operator.lt, Val(self.size(rep, m), T.U32),
            self.literal(T.MOST_KEYS)))
        self.owe(st, room, "room to keep", n.line,
                 "the key is there, or there is room for one more")
        out = self.e.uf(f"keep!{rep}", [m.sort(), k.sort(), v.sort()],
                        m.sort())(m, k, v)
        self.define(has(out) == z3.Store(has(m), k,
                                         z3.BoolVal(True, self.ctx)))
        self.define(vals(out) == z3.Store(vals(m), k, v))
        self.define(z3.Implies(old, z3.And(
            ln(out) == ln(m), self.order(rep, out) == self.order(rep, m))))
        self.define(z3.Implies(z3.And(room, z3.Not(old)),
                               self.one_more(ln(out), ln(m))))
        return Val(out, rep)

    def b_forget(self, n, a, st):
        z3 = self.z3
        rep, m = self.map_of(a[0])
        has, vals, ln = self.mapped(rep)
        k = self.coerce(a[1], rep.args[0], st, n.line).term
        old = self.held(rep, m, k)
        out = self.e.uf(f"forget!{rep}", [m.sort(), k.sort()],
                        m.sort())(m, k)
        self.define(has(out) == z3.Store(has(m), k,
                                         z3.BoolVal(False, self.ctx)))
        self.define(vals(out) == vals(m))
        # What was not there is not missed.
        self.define(z3.Implies(z3.Not(old), z3.And(
            ln(out) == ln(m), self.order(rep, out) == self.order(rep, m))))
        self.define(z3.Implies(old, self.one_more(ln(m), ln(out))))
        # And whoever is left, there is someone left.
        q = z3.Const("q!left", k.sort())
        self.define(z3.ForAll([q], z3.Implies(
            z3.And(z3.Select(has(m), q), q != k), self.some(ln(out)))))
        return Val(out, rep)

    def b_keys(self, n, a, st):
        """Each key once. Where each is has a name, so that whoever has been
           through them all has seen any one."""
        z3 = self.z3
        rep, m = self.map_of(a[0])
        has = self.mapped(rep)[0]
        K = rep.args[0]
        lst = T.App("list", (K,))
        at, ln, mem = self.listy(lst)
        out, k = self.order(rep, m), self.e.sort(K)
        q = z3.Const("q!keys", k)
        i, j = z3.Const("i!keys", self.u32), z3.Const("j!keys", self.u32)
        where = self.e.uf(f"where!{rep}", [out.sort(), k], self.u32)
        self.define(ln(out) == self.size(rep, m))
        self.define(z3.ForAll([q], mem(q, out) == z3.Select(has(m), q)))

        def place(x):
            """A position in the list. To the solver a number may be less than
               none, and what is said here of one that is would be false."""
            small = self.e.num.in_type(x, 32, False)
            fits = self.below(x, ln(out))
            return fits if small is None else z3.And(small, fits)
        self.define(z3.ForAll([q], z3.Implies(z3.Select(has(m), q), z3.And(
            place(where(out, q)), at(out, where(out, q)) == q))))
        self.define(z3.ForAll([i], z3.Implies(
            place(i), z3.Select(has(m), at(out, i)))))
        apart = self.compare(operator.lt, Val(at(out, i), K),
                             Val(at(out, j), K)) \
            if rep.name == "ordered" else at(out, i) != at(out, j)
        self.define(z3.ForAll([i, j], z3.Implies(z3.And(
            place(i), place(j), self.below(i, j)), apart)))
        return Val(out, lst)

    def b_lowest(self, n, a, st):
        """Of the keys, the one that none is beyond."""
        rep, m = self.map_of(a[0])
        ln = self.size(rep, m)
        self.owe(st, self.some(ln), "a key to find", n.line,
                 "the map is not empty")
        return self.extreme(n.fn.id, rep, m, [], self.some(ln),
                            operator.le if n.fn.id == "lowest"
                            else operator.ge)

    b_highest = b_lowest

    def b_key_above(self, n, a, st):
        """The nearest key on one side of another, where there is one."""
        rep, m = self.map_of(a[0])
        k = self.coerce(a[1], rep.args[0], st, n.line)
        up = n.fn.id == "key_above"
        ln = self.size(rep, m)
        far = self.extreme("highest" if up else "lowest", rep, m, [],
                           self.some(ln), operator.ge if up else operator.le)
        side = operator.gt if up else operator.lt
        there = self.z3.And(self.some(ln), self.compare(side, far, k))
        self.owe(st, there, "a key to find", n.line,
                 f"a key is {'above' if up else 'below'} that one")
        return self.extreme(n.fn.id, rep, m, [k.term], there,
                            operator.le if up else operator.ge,
                            lambda q: self.compare(side, q, k))

    b_key_below = b_key_above

    def extreme(self, name, rep, m, more, there, first,
                among=lambda q: None):
        """If `there` is one, the first of the keys `among` which it is. It
           depends on which keys there are, and so on nothing else of `m`."""
        z3, K = self.z3, rep.args[0]
        has = self.mapped(rep)[0](m)
        k = self.e.sort(K)
        out = Val(self.e.uf(f"{name}!{rep}", [has.sort(), *(
            x.sort() for x in more)], k)(has, *more), K)
        q = z3.Const("q!first", k)

        def one_of(v):
            got = among(v)
            held = z3.Select(has, v.term)
            return held if got is None else z3.And(held, got)
        self.define(z3.Implies(there, z3.And(one_of(out), z3.ForAll(
            [q], z3.Implies(one_of(Val(q, K)),
                            self.compare(first, out, Val(q, K)))))))
        return out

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
        st = replace(base, env=env, path=path)
        # Each arm owed whatever it made its type's `where`, so what the
        # two come to has it as well. How large its numbers can be is left
        # to the arms, which say it already.
        for nm, x in env.items():
            if x is not None and not x.term.eq(sa.env[nm].term) \
                    and not x.term.eq(sb.env[nm].term):
                more = self.typed(x, st, 1)
                self.restated |= {f.get_id() for f in more.path[len(st.path):]}
                st = more
        return self.choose(c, va, vb, sa, sb), st

    def choose(self, c, a, b, sa, sb):
        if a is None or b is None:
            return None
        if a.term.eq(b.term):
            return a
        z3 = self.z3
        na, nb = self.num(a.ty), self.num(b.ty)
        ty = a.ty
        if na and nb and a.ty != b.ty:
            ty = T.unify_num(*[T.underlying(T.strip(t), self.types)
                               for t in (a.ty, b.ty)])
            if ty is not T.INT_LIT:
                a, b = self.coerce(a, ty, sa, self.line), \
                    self.coerce(b, ty, sb, self.line)
        elif a.ty != b.ty:
            ty = T.common(a.ty, b.ty, self.types)
        if ty is None or a.term.sort() != b.term.sort():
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

        lent = [(p, ty, node) for (p, ty), node in zip(k.params, nodes)
                if isinstance(ty, T.Ref) and ty.mut]

        def leave(st):
            """The callee's frame after the call."""
            after = dict(env)
            for p, ty, _ in lent:
                after[p], st = self.unknown(f"{p}!post", ty, st)
            return after, st

        def hand_back(after, st):
            """Everything lent, back where it came from. That is a write,
               which may owe something, so what was promised of it has to
               be known by now."""
            for p, _, node in lent:
                if node is not None and base_path(node)[0] is not None:
                    st = self.write(node, after[p], st, line)
            return st

        for fv in k.fails:
            after, s = leave(st)
            payload = {}
            for f in fv.payload:
                payload[f.name], s = self.unknown(
                    f.name, T.resolve(f.ty, self.types, "", []), s)
            if fv.when is not None:
                s = self.know_clause(fv.when, {**after, **payload}, s)
            s = hand_back(after, s)
            self.raised.append(Exit(fv.name, payload, s, line))

        after, st = leave(st)
        out = None
        if k.ret is not None:
            out, st = self.unknown(f"{k.name}!ret", k.ret, st)
            after["result"] = out
        for e in k.ensures:
            st = self.know_clause(e, after, st, env)
        return out, hand_back(after, st)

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
        self.owe(st, self.z3.And(
            self.compare(operator.lt, now, was),
            self.compare(operator.ge, now, self.literal(0))), kind, line, note)

    # ── execution
    def run(self, n, st, want=None):
        """Execute `n`. Returns its value and the state after it. `want`
           is the type its context expects, which only a literal needs."""
        rule = getattr(self, "x_" + type(n).__name__, None)
        if rule is None:
            raise Unmodelled(type(n).__name__)
        return rule(n, st, want)

    # ── floats
    #
    # Each operation is a call that promises nothing, so its answer is any
    # value of its type and no two are known to agree. A NaN is in no order
    # and not equal to itself, so `x == x` is a question like any other: it
    # must never become the solver's `==`, which says yes.
    def floating(self, *vs):
        return any(T.is_float(T.underlying(T.strip(v.ty), self.types))
                   for v in vs if v is not None)

    def anything(self, ty, st):
        """A value of this type, and nothing is known of which."""
        if self.in_spec:
            raise Unmodelled("a float in a specification")
        return self.unknown("float", ty, st)

    def x_Lit(self, n, st, want):
        if isinstance(n.value, float):
            return self.anything(T.Prim(f"f{n.value.width}"), st)
        if isinstance(n.value, bool):
            return Val(self.z3.BoolVal(n.value, self.ctx), T.BOOL), st
        if isinstance(n.value, int):
            v = self.literal(n.value)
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
        # The least i8 is -128, and there is no 128.
        v, st = self.run(n.e, st, want if n.op == "-" and not isinstance(
            n.e, Lit) else None)
        if n.op == "!":
            return Val(self.z3.Not(v.term), T.BOOL), st
        if self.floating(v):
            return self.anything(v.ty, st)
        if v.lit is not None:
            return self.literal(-v.lit), st
        return self.arith("-", self.literal(0), v, st, n.line), st

    def x_Bin(self, n, st, want):
        z3, op = self.z3, n.op
        if op in ("&&", "||", "==>"):
            # The right operand runs only if the left lets it, so it runs
            # on a path that knows so.
            a, st = self.run(n.l, st)
            go = z3.Not(a.term) if op == "||" else a.term
            r = self.branch(n.r, st.know(go), None)
            skip = Val(z3.BoolVal(op != "&&", self.ctx), T.BOOL)
            if r is None:
                return skip, st.know(z3.Not(go))
            join = {"&&": z3.And, "||": z3.Or, "==>": z3.Implies}[op]
            _, out = self.merge(go, r, (skip, st.know(z3.Not(go))), st)
            return Val(join(a.term, r[0].term), T.BOOL), out
        a, st = self.run(n.l, st)
        b, st = self.run(n.r, st)
        if a is None or b is None:
            raise Unmodelled(f"`{op}` on something with no value")
        if op != "in" and self.floating(a, b):
            return self.anything(T.BOOL if op in COMPARE else a.ty, st)
        if op in ("in", "==", "!=") and any(
                T.holds_float(v.ty, self.types) for v in (a, b)):
            raise Unmodelled(f"`{op}` on what holds a float")
        if op == "in":
            rep = T.underlying(T.strip(b.ty), self.types)
            _, _, mem = self.listy(rep)
            a = self.coerce(a, rep.args[0], st, n.line)
            return Val(mem(a.term, b.term), T.BOOL), st
        if not (self.num(a.ty) and self.num(b.ty)):
            if op in COMPARE and a.term.sort() == b.term.sort() \
                    and T.key_fields(T.strip(a.ty), self.types):
                return Val(self.compare(COMPARE[op], a, b), T.BOOL), st
            if op not in ("==", "!=") or a.term.sort() != b.term.sort():
                raise Unmodelled(f"`{op}` on {a.ty} and {b.ty}")
            eq = a.term == b.term
            return Val(eq if op == "==" else z3.Not(eq), T.BOOL), st
        if op in COMPARE:
            return Val(self.compare(COMPARE[op], a, b), T.BOOL), st
        return self.arith(op, a, b, st, n.line), st

    def arith(self, op, a, b, st, line):
        """The exact result, which fits: that is what an operation
           requires. Division also requires a divisor."""
        ty = concrete(T.unify_num(*[T.underlying(T.strip(v.ty), self.types)
                                    for v in (a, b)]))
        if op in ("/", "%"):
            self.owe(st, self.compare(operator.ne, b, self.literal(0)),
                     "division", line, "the divisor is not zero")
        return self.fit(self.e.num.exact(op, self.exact(a), self.exact(b)),
                        ty, st, line, f"`{op}` stays inside {ty}")

    def x_FieldGet(self, n, st, want):
        o, st = self.run(n.obj, st)
        rep = T.underlying(T.strip(o.ty), self.types) if o else None
        if not isinstance(rep, T.Named) or \
                (rep.name, n.name) not in self.tc.field_ty:
            raise Unmodelled(f"field {n.name} on {rep}")
        acc = getattr(self.e.datatypes[rep.name], f"{rep.name}_{n.name}")
        v = Val(acc(o.term), self.tc.field_ty[(rep.name, n.name)])
        return v, self.ranged(v, st)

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
                self.z3.BoolVal(True, self.ctx) if vn == "_" else \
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
            outs = [(None, self.branch(n.value, st, want))]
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
        return self.join([(self.fresh("exit", self.z3.BoolSort(self.ctx)), o)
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
        fired = self.fresh("budget!exhausted", self.z3.BoolSort(self.ctx))
        no = self.z3.Not(fired)
        return self.join([
            (no, self.branch(n.body, st.know(no), want)),
            (fired, self.branch(n.els, self.havoc([n.body], st.know(fired)),
                                want))], st)

    def x_Hold(self, n, st, want):
        """Nothing is known of what is held but its type: others may ask
           between one look and the next. So the handle says nothing."""
        v, st = self.run(n.call, st)
        ty = T.App("held", (T.strip(v.ty),))
        return Val(self.fresh("held", self.e.sort(ty)), ty), st

    def x_Serve(self, n, st, want):
        """Each is a call that nobody sees the answer of, for any `it`. They
           write nothing here, so what is known is known after as well."""
        v, st = self.run(n.port, st, T.Prim("u16"))
        self.coerce(v, T.Prim("u16"), st, n.line)
        for part in (n.body, n.els):
            call = part.stmts[0]
            k = self.contract(self.c.fns[call.fn.id])
            ty = next(t for (_, t), a in zip(k.params, call.args)
                      if isinstance(a, Name) and a.id == "it")
            who, one = self.unknown("it", T.strip(ty), st)
            self.branch(part, one.bind("it", who), None)
        return None, st

    def x_Task(self, n, st, want):
        """It writes nothing, so it is a call, or its `else` if it may not
           have ended. Those beside it are gone through in turn."""
        if n.els is None:
            return self.run(n.call, st, want)
        out = self.fresh("task!exhausted", self.z3.BoolSort(self.ctx))
        no = self.z3.Not(out)
        ran = self.branch(n.call, st.know(no), want)
        want = ran[0].ty if ran else want
        return self.join([(no, ran), (out, self.branch(
            n.els, st.know(out), want))], st)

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
            return self.collection(name, n, st, want)
        if name in T.FLOAT_OPS or name in T.BUILTIN_SIGS and T.is_float(
                T.BUILTIN_SIGS[name][1]):
            args, st = self.args(n.args, [None] * len(n.args), st)
            if name in ("f32_from_bits", "f64_from_bits"):
                self.coerce(args[0], T.BUILTIN_SIGS[name][0][0], st, n.line)
            wide = T.underlying(T.strip(args[0].ty), self.types)
            return self.anything(
                wide if name == "sqrt" else
                T.Prim("u" + wide.name[1:]) if name == "to_bits" else
                T.BUILTIN_SIGS[name][1] if name in T.BUILTIN_SIGS else
                T.Prim(name), st)
        builtin = getattr(self, "b_" + name, None)
        if builtin is not None:
            args, st = self.args(n.args, [None] * len(n.args), st)
            out = builtin(n, args, st)
            # That a key is one its type can hold is so where it was asked for,
            # and not of what a branch not taken would have made (law 5).
            return out, self.typed(out, st) if name in T.ORDER_OPS else st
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
        nodes = list(n.args)
        args, st = self.args(nodes, [t for _, t in k.params], st)
        for i, (_, t) in enumerate(k.params):
            if T.holds(args[i].ty) and isinstance(t, T.Ref):
                # As whoever asked last left it, which is any way its type
                # allows, and nobody is told how this call leaves it.
                args[i], st = self.unknown("kept", t, st)
                nodes[i] = None
        if fn.is_fact:
            return self.unfold(fn, k, args, st, n.line)
        return self.invoke(k, args, nodes, st, n.line)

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

    def collection(self, kind, n, st, want):
        """A list or set written out: exactly these, in this order."""
        z3 = self.z3
        rep = T.underlying(T.strip(want), self.types) if want else None
        if isinstance(rep, T.App) and rep.name in T.MAPS:
            if n.args:
                raise Unmodelled(f"a {rep.name} written out")
            return self.empty_map(rep), st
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
        self.define(z3.ForAll([y], mem(y, out) == z3.Or(
            [z3.BoolVal(False, self.ctx)] + [y == a for a in args])))
        if kind == "__list":
            self.define(ln(out) == len(args))
            for i, a in enumerate(args):
                self.define(at(out, self.coerce(self.literal(i), T.U32,
                                                st, n.line).term) == a)
        return Val(out, rep), st

    # ── builtins: each one's contract, in a line or two
    def b_len(self, n, a, st):
        rep = T.underlying(T.strip(a[0].ty), self.types)
        if rep == T.STR:
            ln = self.e.uf("len!string", [a[0].term.sort()], self.u32)
        elif isinstance(rep, T.App) and rep.name in T.MAPS:
            return Val(self.size(rep, a[0].term), T.U32)
        else:
            ln = self.listy(rep)[1]
        return Val(self.length(ln(a[0].term)), T.U32)

    def b_empty(self, n, a, st):
        return Val(self.b_len(n, a, st).term == 0, T.BOOL)

    def b_append(self, n, a, st):
        z3 = self.z3
        rep = T.underlying(T.strip(a[0].ty), self.types)
        at, ln, mem = self.listy(rep)
        xs, x = a[0].term, self.coerce(a[1], rep.args[0], st, n.line).term
        out = self.e.uf(f"append!{rep}", [xs.sort(), x.sort()],
                        xs.sort())(xs, x)
        y = z3.Const("y!app", x.sort())
        line = n.line
        n, m = Val(self.length(ln(xs)), T.U32), Val(ln(out), T.U32)
        self.length(ln(out))
        room = self.compare(operator.lt, n, self.literal(limits(32, False)[1]))
        # A length is a u32, so this is the `+ 1` in it that must fit.
        self.owe(st, room, "room to append", line,
                 "the list has room for one more")
        self.define(z3.Implies(room, self.e.num.compare(operator.eq, self.exact(m), self.e.num.exact(
                "+", self.exact(n), self.e.num.const(1)))))
        self.define(z3.ForAll([y], mem(y, out) == z3.Or(mem(y, xs), y == x)))
        # `x` is last, and what was there is where it was.
        i = z3.Const("i!app", self.u32)
        self.define(z3.Implies(room, at(out, n.term) == x))
        self.define(z3.ForAll([i], z3.Implies(
            self.below(i, n.term), at(out, i) == at(xs, i))))
        return Val(out, rep)

    def b_make_room(self, n, a, st):
        """The list is what it was, so nothing is written. Whether there was
           the memory is nobody's to know, but if there was, a list can be
           that long."""
        rep = T.underlying(T.strip(a[0].ty), self.types)
        size = Val(self.length(self.listy(rep)[1](a[0].term)), T.U32)
        more = self.coerce(a[1], T.U32, st, n.line)
        yes = self.fresh("room", self.z3.BoolSort(self.ctx))
        self.define(self.z3.Implies(yes, self.e.num.compare(
            operator.le,
            self.e.num.exact("+", self.exact(size), self.exact(more)),
            self.e.num.const(limits(32, False)[1]))))
        return Val(yes, T.BOOL)

    def b_pair(self, n, a, st):
        a = [self.coerce(v, concrete(T.strip(v.ty)), st, n.line) for v in a]
        ty = T.App("tuple", tuple(v.ty for v in a))
        return Val(self.e.uf(f"mk!{ty}", [v.term.sort() for v in a],
                             self.e.sort(ty))(*[v.term for v in a]), ty)

    b_triple = b_pair

    def b_shl(self, n, a, st):
        x = self.coerce(a[0], T.U32, st, n.line)
        out = self.e.num.shift(n.fn.id, self.exact(x), self.exact(a[1]))
        return Val(self.e.num.store(out, 32, False), T.U32)

    b_shr = b_shl

    def b_min(self, n, a, st):
        if len(a) != 2:
            raise Unmodelled("min and max take two")
        op = operator.le if n.fn.id == "min" else operator.ge
        return self.choose(self.compare(op, *a), a[0], a[1], st, st)

    b_max = b_min

    def b_abs(self, n, a, st):
        v = self.coerce(a[0], concrete(a[0].ty), st, n.line)
        if not self.num(v.ty)[1]:
            return v
        neg = self.compare(operator.lt, v, self.literal(0))
        minus = self.arith("-", self.literal(0), v, st.know(neg), n.line)
        return Val(self.z3.If(neg, minus.term, v.term), v.ty)

    def b_scatter(self, n, a, st):
        """Some function of the three, and no more than the mask. Which one is
           nobody's to know, so that a proof holds whatever the hash."""
        U64 = T.Prim("u64")
        s, k, m = (self.coerce(v, ty, st, n.line) if self.num(v.ty) else v
                   for v, ty in zip(a, (U64, U64, T.U32)))
        f = self.e.uf("scatter!", [v.term.sort() for v in (s, k, m)], self.u32)
        row = Val(self.length(f(s.term, k.term, m.term)), T.U32)
        return self.choose(self.compare(operator.le, row, m), row, m, st, st)

    def b_popcount(self, n, a, st):
        v = self.coerce(a[0], concrete(a[0].ty), st, n.line)
        return Val(self.e.num.store(self.e.num.popcount(v.term), 32, False),
                   T.U32)

    # ── quantifiers
    def x_Quant(self, n, st, want):
        z3 = self.z3
        if n.over_type:
            raise Unmodelled("quantifying over a type")
        if n.kind == "count":
            raise Unmodelled("`count` needs cardinality")
        places = None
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
                return z3.And(self.compare(operator.le, lo, x),
                              self.compare(operator.lt, x, hi))
        elif isinstance(n.src, Call) and isinstance(n.src.fn, Name) \
                and n.src.fn.id == "keys":
            # Of the keys, and not of the list there would be of them.
            (m,), st = self.args(n.src.args, [None], st)
            rep, m = self.map_of(m)
            ty, has = rep.args[0], self.mapped(rep)[0](m)

            def inside(v):
                m = z3.Select(has, v)
                if self.num(ty) is None:
                    # A record, and what is so of any one of its type.
                    is_one = self.typed(Val(v, ty), State({}, (), None)).path
                    return conj(z3, (m, *is_one))
                small = self.e.num.in_type(v, *self.num(ty))
                return m if small is None else z3.And(m, small)
        else:
            xs, st = self.run(n.src, st)
            rep = T.underlying(T.strip(xs.ty), self.types)
            at, ln, mem = self.listy(rep)
            ty = rep.args[0]
            if rep.name == "list":
                places = (lambda i: at(xs.term, i), self.length(ln(xs.term)),
                          lambda x: mem(x, xs.term))

            def inside(v):
                k = self.num(ty)
                small = self.e.num.in_type(v, *k) if k else None
                m = mem(v, xs.term)
                return m if small is None else z3.And(m, small)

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
        once = self.once(n.var, v, p, places, inside)
        if n.kind == "one":
            return Val(conj(z3, (z3.Exists([v], z3.And(
                inside(v), p, z3.ForAll([o], z3.Implies(at_o, o == v)))),
                *once)), T.BOOL), st
        self.owe(st, some, "`the` names something", n.line, show(n))
        for f in once:
            self.owe(st, f, "`the` names one item", n.line, show(n))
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
        v = Val(self.choices[key][1], ty)
        return v, st if self.bound else self.ranged(v, st)

    def once(self, var, v, p, places, inside):
        """That no two places of a list have what `p` is so of. Two items that
           are equal are two items, and membership sees one. What is at a
           place is a member, and that is all a definition may say of it: that
           it fits its type is false of a list no branch made."""
        if places is None:
            return ()
        z3, (at, n, member) = self.z3, places
        i, j = (z3.Const(f"{var}@{len(self.bound)}{end}", self.u32)
                for end in ("!i", "!j"))
        zero = self.literal(0)

        def held(k):
            return z3.And(self.compare(operator.le, zero, Val(k, T.U32)),
                          self.below(k, n))

        def match(k):
            return z3.And(held(k), inside(at(k)),
                          z3.substitute(p, (v, at(k))))
        self.define(z3.ForAll([i], z3.Implies(held(i), member(at(i)))))
        return (z3.ForAll([i, j], z3.Implies(z3.And(match(i), match(j)),
                                             i == j)),)


COMPARE = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
           "<=": operator.le, ">": operator.gt, ">=": operator.ge}


# ── small things ────────────────────────────────────────────────────────

def concrete(ty):
    """A literal's type, once it has to be one."""
    return T.U32 if ty is T.INT_LIT else ty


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

def solver(z3, rlimit, facts, seed=SEED, plain=False):
    """A solver holding these facts, in a context of its own. A verdict is
       then a function of the question; in a shared context it also
       depended on what had been asked before."""
    z3.set_param("smt.random_seed", seed)
    z3.set_param("sat.random_seed", seed)
    facts = afresh(z3, facts)
    ctx = facts[0].ctx if facts else z3.Context()
    s = z3.SimpleSolver(ctx=ctx) if plain else z3.Solver(ctx=ctx)
    s.set("rlimit", rlimit)
    s.set("random_seed", seed)
    told(z3, s, facts)
    return s


def told(z3, s, facts):
    """`s.add`, which first asks of each at length whether it is a bool."""
    for f in facts:
        z3.Z3_solver_assert(s.ctx.ref(), s.solver, f.as_ast())


def afresh(z3, facts):
    """The same facts, in a context with nothing else in it. They go as
       text. Translated, they take with them every record in the program,
       and z3 puts terms in the order they were made: two records added to
       `std/bytes` lost three proofs in `benchmarks/lru`, which has neither."""
    # One that is only `true` is not always printed, and says nothing.
    facts = [f for f in facts if not z3.is_true(f)]
    if not facts:
        return ()
    # z3 can print a sort after a datatype that has one inside.
    # What it prints depends on who holds its terms, so a solver has to.
    s = z3.Solver(ctx=facts[0].ctx)
    told(z3, s, facts)
    said, claims, rest = s.to_smt2().partition("\n(assert")
    lines = said.split("\n")
    lines.sort(key=lambda x: not x.startswith("(declare-sort "))
    out = tuple(z3.parse_smt2_string("\n".join(lines) + claims + rest,
                                     ctx=z3.Context()))
    assert len(out) == len(facts)
    return out


def discharge(z3, facts, goal, written=True, rlimit=RLIMIT, seed=SEED,
              plain=False):
    """One query, bounded by step count and pinned, and if it is to be
       `written`, hashed so the proof is an artefact someone else can
       re-check."""
    s = solver(z3, rlimit, tuple(facts) + (z3.Not(goal),), seed,
               plain)
    query = digest(s) if written else ""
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
    return out


def digest(s):
    """The whole query, in the solver's own words. Printing it for a reader
       shortens a long formula to `...`, and two different queries then
       had one digest."""
    return hashlib.sha256(s.to_smt2().encode()).hexdigest()


class Already:
    """What is owed is often word for word something already known: a field
       write owes the whole of its type's `where`, and most of that is
       about the fields it did not touch. The solver simplifies whatever it
       is asked, and here that has made a fact and the goal one term, so
       the fact without the goal is a contradiction and nothing is left to
       search for. Two obligations in three are like this."""

    def __init__(self, z3, restated, written=True):
        self.z3, self.restated, self.written = z3, restated, written
        self.ids, self.forms, self.spoken = {}, {}, {}

    def ident(self, f):
        """Which term this is: the same number for the same term. Asking
           the solver's library is slow, and the same objects come back
           for every obligation."""
        if id(f) not in self.ids:
            # Held, because a number is only good while what it is of lives.
            self.ids[id(f)] = (f, f.get_id())
        return self.ids[id(f)][1]

    def form(self, f):
        """Which term this comes to, simplified."""
        k = self.ident(f)
        if k not in self.forms:
            self.forms[k] = self.z3.simplify(f)
        return self.ident(self.forms[k])

    def choice(self, fs):
        """What decides which of two records or lists a formula speaks of,
           if anything does: the condition of an `if` that changed one."""
        z3, seen, todo = self.z3, set(), list(fs)[::-1]
        while todo:
            t = todo.pop()
            if t.get_id() in seen:
                continue
            seen.add(t.get_id())
            if z3.is_quantifier(t):
                todo.append(t.body())
            elif z3.is_app(t):
                if t.decl().kind() == z3.Z3_OP_ITE \
                        and t.sort().kind() in (
                            z3.Z3_DATATYPE_SORT, z3.Z3_UNINTERPRETED_SORT) \
                        and self.closed(t.arg(0)):
                    return t.arg(0)
                todo += t.children()
        return None

    def closed(self, t):
        """Nothing under it belongs to a quantifier above it."""
        z3, todo = self.z3, [t]
        while todo:
            t = todo.pop()
            if z3.is_var(t):
                return False
            if not z3.is_quantifier(t):
                todo += t.children()
        return True

    def plainly(self, facts, goal, written):
        """Proved from the facts that are not about every element, or None.
           A goal that is not either is mostly arithmetic, and is lost
           among those that are."""
        if self.things(goal)[1]:
            return None
        plain = tuple(f for f in facts if not self.things(f)[1])
        if len(plain) == len(facts):
            return None
        r = discharge(self.z3, plain, goal, written)
        return r if r.kind == "PROVED" else None

    def apart(self, f):
        """The facts that `f` is the conjunction of."""
        return [x for c in f.children() for x in self.apart(c)] \
            if self.z3.is_and(f) else [f]

    def by_cases(self, facts, goal, depth):
        """An `if` leaves one record or the other, and under an `all` that
           is a question at every place it is read. Settled first, once
           each way, each is often nothing. Where the goal itself does not
           ask, a little is spent on the whole first, since most need no
           more. None if there is no such `if`. Nothing here is hashed: only
           the question as it was asked is."""
        z3 = self.z3
        on = self.choice((goal, *facts)) if depth else None
        if on is None:
            return None
        cost = 0
        if self.choice((goal,)) is None:
            r = discharge(z3, facts, goal, False, SMOKE_RLIMIT)
            if r.kind != "UNKNOWN":
                return r
            cost = r.cost
        for way in (True, False):
            v = z3.BoolVal(way, ctx=goal.ctx)
            want, *some = [z3.simplify(z3.substitute(f, (on, v)))
                           for f in (goal, *facts)]
            some = [x for f in some for x in self.apart(f)
                    if not z3.is_true(x)]
            some = self.about([*some, on if way else z3.Not(on)], want)
            got = self.plainly(some, want, False) \
                or self.by_cases(some, want, depth - 1) \
                or discharge(z3, some, want, False)
            if got.kind != "PROVED":
                return None
            cost += got.cost
        return Result("PROVED", "", "", cost)

    def things(self, f):
        """The records and lists a formula speaks of, and whether it says
           something of all of anything."""
        # Each term's from its parts', and kept, because facts are made of
        # one another's terms. `f` is held and holds its own, so that a
        # term's id stays its own.
        z3, spoken, top = self.z3, self.spoken, self.ident(f)
        todo = [] if top in spoken else [(top, f, None)]
        while todo:
            k, t, parts = todo.pop()
            if k in spoken:
                continue
            if parts is None:
                every = z3.is_quantifier(t)
                parts = [(x.get_id(), x) for x in (
                    (t.body(),) if every else
                    t.children() if z3.is_app(t) else ())]
                todo.append((k, t, parts))
                todo += [(j, x, None) for j, x in parts if j not in spoken]
                continue
            names, every = NOTHING, z3.is_quantifier(t)
            for j, _ in parts:
                more, all_ = spoken[j]
                every = every or all_
                if not more <= names:
                    names = names | more if names else more
            if not parts and z3.is_app(t) and t.sort().kind() in (
                    z3.Z3_DATATYPE_SORT, z3.Z3_UNINTERPRETED_SORT) \
                    and t.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                names = frozenset((t.decl().name(),))
            spoken[k] = names, every
        return spoken[top]

    def about(self, facts, goal):
        """The facts without those that say something of every part of
           things the goal has nothing to do with. Each such fact is one
           more the solver tries everywhere, and a program with two
           structures in it paid for both at every step. Fewer facts prove
           nothing false."""
        mine, _ = self.things(goal)
        groups = [n for n, every in map(self.things, facts) if every]
        mine, grew = set(mine), True
        while grew:
            grew = False
            for g in groups:
                if g & mine and not g <= mine:
                    mine |= g
                    grew = True
        return tuple(f for f in facts
                     for names, every in (self.things(f),)
                     if not every or not names or names & mine)

    def discharge(self, facts, goal):
        want = self.form(goal)
        near = () if self.z3.is_true(self.forms[self.ident(goal)]) else next(
            ((f,) for f in facts if self.form(f) == want), None)
        if near is not None:
            return Result("PROVED", "", digest(solver(
                self.z3, RLIMIT, (*near, self.z3.Not(goal))))
                if self.written else "", 0)
        # Most need nothing clever, so nothing clever is done first, unless
        # there is a crowd of facts about every element to get lost in.
        if sum(map(self.z3.is_quantifier, facts)) <= CROWD:
            r = discharge(self.z3, facts, goal, self.written, SMOKE_RLIMIT)
            if r.kind != "UNKNOWN":
                return r
        r = self.plainly(facts, goal, self.written)
        if r is not None:
            return r
        near = self.about(facts, goal)
        r = None
        if not self.z3.is_true(goal) \
                and self.choice((goal, *near)) is not None:
            # What z3 simplifies to depends on what else its context holds.
            want, *some = afresh(self.z3, (goal, *near))
            r = Already(self.z3, (), False).by_cases(some, want, 3)
        if r is not None and r.kind == "PROVED":
            return Result("PROVED", "", digest(solver(
                self.z3, RLIMIT, (*near, self.z3.Not(goal))))
                if self.written else "", r.cost)
        if len(near) < len(facts):
            r = discharge(self.z3, near, goal, self.written)
            if r.kind == "PROVED":
                return r
        r = discharge(self.z3, facts, goal, self.written)
        if r.kind == "UNKNOWN":
            # What a merge said again follows from the rest, so a verdict
            # without it is as good, and a counterexample easier to find.
            fewer = tuple(f for f in facts
                          if self.ident(f) not in self.restated)
            if len(fewer) < len(facts):
                r = discharge(self.z3, fewer, goal, self.written)
        if r.kind == "UNKNOWN":
            for seed in AGAIN:
                got = discharge(self.z3, facts, goal, self.written,
                                AGAIN_RLIMIT, seed, plain=True)
                if got.kind != "UNKNOWN":
                    return got
        return r


def satisfiable(z3, facts, rlimit=RLIMIT):
    """`sat`, `unsat` or `unknown`."""
    return "sat" if small_example(z3, facts, rlimit) \
        else possible(z3, facts, rlimit)


def small_example(z3, facts, rlimit):
    """Whether something satisfies these with every list in it short. An
       example is all it takes to show they can hold, and a short one is as
       good as any and far easier found."""
    lengths, every, seen, todo = [], False, set(), list(facts)
    while todo:
        t = todo.pop()
        if t.get_id() in seen:
            continue
        seen.add(t.get_id())
        if z3.is_quantifier(t):
            every = True            # what is under it names no one list
            continue
        if z3.is_app(t) and t.decl().name().startswith("len") \
                and t.num_args() == 1:
            lengths.append(t)
        todo += t.children()
    for most in (1, 2, 3) if lengths or every else ():
        few = [n <= most if z3.is_int(n) else z3.ULE(n, most)
               for n in lengths]
        plain = [written_out(z3, f, most + 1, few) for f in facts]
        if possible(z3, (*plain, *few), rlimit) == "sat":
            return True
    return False


def possible(z3, facts, rlimit):
    return str(solver(z3, rlimit, facts).check())


def written_out(z3, f, most, owed):
    """`f` with every `all i in lo .. hi` as the cases it comes to when
       `hi` is no more than `most`, which is added to what is `owed`. The
       two are then the same, and there is nothing left to instantiate."""
    if z3.is_quantifier(f):
        if f.is_forall() and f.num_vars() == 1 and z3.is_implies(f.body()):
            over = below_a_bound(z3, f.body().arg(0))
            whole = f.var_sort(0).kind() == z3.Z3_INT_SORT
            if over is not None and (whole or f.var_sort(0).kind()
                                     == z3.Z3_BV_SORT):
                at = (lambda k: z3.IntVal(k, f.ctx)) if whole else \
                    (lambda k: z3.BitVecVal(k, f.var_sort(0)))
                owed.append(z3.Not(z3.substitute_vars(over, at(most))))
                cases = [z3.substitute_vars(f.body(), at(k))
                         for k in range(most)]
                if whole:           # nothing starts below 0
                    owed.append(z3.Not(z3.substitute_vars(
                        f.body().arg(0), at(-1))))
                return z3.And(*(written_out(z3, c, most, owed)
                                for c in cases))
        return f
    if z3.is_app(f) and f.num_args() and z3.is_bool(f):
        kids = [written_out(z3, c, most, owed) if z3.is_bool(c) else c
                for c in f.children()]
        if any(a is not b for a, b in zip(kids, f.children())):
            if z3.is_and(f):
                return z3.And(*kids)
            if z3.is_or(f):
                return z3.Or(*kids)
            return f.decl()(*kids)
    return f


def below_a_bound(z3, guard):
    """In `lo <= i && i < hi`, the `i < hi`, if `hi` is not about `i`."""
    strip = (z3.Z3_OP_ZERO_EXT, z3.Z3_OP_SIGN_EXT)
    todo = [guard]
    while todo:
        c = todo.pop()
        if z3.is_and(c):
            todo += c.children()
        elif z3.is_app(c) and c.num_args() == 2 and c.decl().kind() in (
                z3.Z3_OP_LT, z3.Z3_OP_SLT, z3.Z3_OP_ULT):
            i, hi = c.children()
            while z3.is_app(i) and i.decl().kind() in strip:
                i = i.arg(0)
            if z3.is_var(i) and z3.get_var_index(i) == 0:
                seen, free = [hi], True
                while seen:
                    t = seen.pop()
                    if z3.is_var(t) or z3.is_quantifier(t):
                        free = False
                        break
                    seen += t.children()
                if free:
                    return c
    return None


# ── declarations ────────────────────────────────────────────────────────

def verify(checker, only=None, numbers=(Integers, Bits), workers=None,
           written=True, proofs=None):
    """Every obligation in the program, with a verdict for each. No
       declaration's proof depends on another's, so a long program is
       shared among as many processes as there are processors; `workers`
       says how many instead. Each query is hashed unless it need not be
       `written`, which only a report of the proof wants. What `proofs` holds
       is left out, and what is proved goes into it."""
    jobs = [("type", n) for n, d in sorted(checker.types.items())
            if not only and (d.where or d.linear)]
    jobs += [("fn", n) for n in sorted(checker.fns) if not only or n in only]
    if proofs is not None:
        jobs = [j for j in jobs if not proofs.holds(j)]
    done = {}
    for job, obs, saw in settled(checker, jobs, numbers, workers, written):
        done[job] = obs
        if proofs is not None and all(o.result.kind == "PROVED" for o in obs):
            proofs.keep(job, saw)
    return [o for job in jobs for o in done[job]]


def settled(checker, jobs, numbers, workers, written):
    """Each job as it is finished, what it owed and what it looked at. Not in
       turn: a proof that waited for a slower one would be lost with it, if
       this were stopped."""
    workers = workers or min(os.cpu_count() or 1, len(jobs) // 4)
    if workers < 2 or "fork" not in multiprocessing.get_all_start_methods():
        render = Renderings(checker, numbers, written)
        for job in jobs:
            yield job, settle(checker, render, *job), render.saw()
        return
    with multiprocessing.get_context("fork").Pool(
            workers, starting, (checker, numbers, written)) as pool:
        yield from pool.imap_unordered(started, jobs)


def settle(checker, render, what, name):
    if what == "type":
        d = checker.types[name]
        return render(lambda g: guarded(
            g, f"type {name}", d.line, None, lambda: verify_type(g, d)))
    fn = checker.fns[name]
    return render(lambda g: guarded(
        g, name, fn.line, fn, lambda: verify_fn(g, fn)))


WORKER = []                        # what a worker process is working on


def starting(*what):
    WORKER[:] = [what[0], Renderings(*what)]


def started(job):
    return job, settle(*WORKER, *job), WORKER[1].saw()


class Renderings:
    """Do something with the first rendering of numbers that can."""

    def __init__(self, checker, numbers=(Integers, Bits), written=True):
        self.checker, self.numbers, self.made = checker, numbers, {}
        self.written = written

    def saw(self):
        """What has been looked at since this was last asked."""
        out = set()
        for g in self.made.values():
            out |= g.c.log
            g.c.log.clear()
        return out

    def __call__(self, go):
        for k in self.numbers:
            if k not in self.made:
                self.made[k] = Engine(self.checker, k)
                self.made[k].written = self.written
            try:
                return go(self.made[k])
            except NeedsBits:
                if k is self.numbers[-1]:
                    raise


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
    done, seen, already = [], set(), Already(z3, g.restated, g.written)
    for kind, ln, note, facts, goal in g.owed:
        if goal is None:
            done.append(Obligation(kind, owner, ln, note,
                                   Result("UNMODELLED", note)))
            continue
        key = (kind, ln, already.ident(goal), tuple(map(already.ident, facts)))
        if key not in seen:
            seen.add(key)
            done.append(Obligation(kind, owner, ln, note,
                                   already.discharge(facts, goal)))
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
    st = g.ranged(v, State({}))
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
    # Whatever they are, they are values of their types.
    some = State({})
    for x in [*env.values(), *exit_env.values()]:
        some = g.ranged(x, some)
    after = st.know(*some.path)
    for e in fn.ensures:
        try:
            if fn.body is None:         # nobody else will prove it defined
                p, after = g.clause(e, exit_env, after, env)
                known, after = some, after.know(p)
            else:
                with g.quietly():
                    p, known = g.clause(e, exit_env, some, env)
        except Unmodelled as u:
            g.cannot("postcondition non-trivial", line, str(u))
            continue
        facts = tuple(g.defs) + known.path
        r = discharge(z3, facts, p, g.written, SMOKE_RLIMIT)
        if r.kind == "UNKNOWN" and not small_example(
                z3, (*facts, z3.Not(p)), RLIMIT):
            r = discharge(z3, facts, p, g.written)
        extra.append(Obligation(
            "postcondition non-trivial", owner, line,
            "an `ensures` that is a tautology claims nothing",
            Result("REFUTED" if r.kind == "PROVED" else "PROVED",
                   "it is a tautology" if r.kind == "PROVED" else "",
                   r.digest, r.cost)))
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
        if possible(z3, tuple(g.defs) + end.path, SMOKE_RLIMIT) == "unsat":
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
    return Renderings(checker)(lambda g: _implies(g, fn, hyps, goals))


def _implies(g, fn, hyps, goals):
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
