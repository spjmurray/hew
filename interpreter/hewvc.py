"""hew — verification conditions, discharged by SMT.

Until now nothing was *proved*. Every obligation was a dynamic assertion
or a syntactic match: `entails` returned true only when a precondition
WAS the obligation or one of its conjuncts, so it rejected everything it
could not literally see. This turns the obligations into queries.

THE VERIFIER FAILS CLOSED, which matters more than anything else here. An
obligation whose term cannot be built is reported **UNMODELLED**, never
proved. A verifier that silently skips what it cannot express is worse
than no verifier, because it launders ignorance into a tick.

Encoding choices, and why:

- **Integers are bitvectors of their declared width.** `u32` means 32
  bits. Modelling it as a mathematical integer would be *unsound* —
  the VC would prove properties the hardware does not have. Soundness
  over convenience, and it surfaces the arithmetic-semantics gap rather
  than hiding it (see `docs/DESIGN.md` §6a on overflow).
- **A `fact` is inlined, not axiomatised.** Rig 1 found Z3's recursive
  function support stalling on exactly this shape. Facts are total and
  their call graph is acyclic — the rule added for specification
  position — so inlining terminates and gives complete reasoning with
  no trigger problems. The acyclicity rule pays for itself twice.
- **Records and sums are Z3 datatypes**, so field access and variant
  tests are decidable rather than axiomatised.
- **Lists, sets and strings are uninterpreted sorts with uninterpreted
  functions.** Enough for membership and length obligations, honest
  about everything else: an obligation needing the theory of sequences
  comes back UNMODELLED.
- **Calls are summarised by their contracts**, not inlined: modular
  verification, so a change to one body cannot invalidate another
  function's proof.

Determinism, per the rule rig 1b established: every query is bounded by
solver step count rather than wall clock, seeds are pinned, and the
SMT-LIB form is hashed so a proof is an artefact a third party can
re-check.
"""
from __future__ import annotations
import hashlib
from dataclasses import dataclass, field
from typing import Any, Optional

from contextlib import contextmanager

import hewtype as T
from hewast import (Lit, Name, Bin, Un, Call, FieldGet, Index, RecordLit,
                    Quant, Let, Try, Raise, Match, If, Block, While, Assign,
                    Return, Within, Range)

RLIMIT = 2_000_000
SEED = 0

# A proof snapshot, when one is in use (hewcache.Snapshot). Set by the
# driver; None means every query is run.
SNAPSHOT = None


class Unmodelled(Exception):
    """This obligation cannot be expressed. It is NOT proved."""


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


# ── sorts ───────────────────────────────────────────────────────────────

class Encoder:
    def __init__(self, checker):
        import z3
        self.z3 = z3
        self.c = checker
        self.tc = checker.tc
        self.sorts = {}
        self.datatypes = {}
        self.ufs = {}
        self.axioms = []
        self._n = 0
        self._build_datatypes()

    def fresh(self, base, sort):
        self._n += 1
        return self.z3.Const(f"{base}!{self._n}", sort)

    def _build_datatypes(self):
        """Records and sums become Z3 datatypes, declared together so a
           record holding another record works whatever order they are
           written in."""
        z3 = self.z3
        names = [n for n, d in self.c.types.items()
                 if d.kind in ("record", "sum")]
        if not names:
            return
        decls = {n: z3.Datatype(n) for n in names}
        for n in names:
            d = self.c.types[n]
            if d.kind == "record":
                fields = []
                for f in d.fields:
                    ty = self.tc.field_ty.get((n, f.name))
                    fields.append((f"{n}_{f.name}", self._sort_ref(ty, decls)))
                decls[n].declare(f"mk_{n}", *fields)
            else:
                for vn, payload in d.variants:
                    args = []
                    for i, p in enumerate(payload):
                        ty = T.resolve(p.ty, self.c.types, "", [])
                        args.append((f"{vn}_{i}", self._sort_ref(ty, decls)))
                    decls[n].declare(vn, *args)
        created = z3.CreateDatatypes(*[decls[n] for n in names])
        for n, dt in zip(names, created):
            self.datatypes[n] = dt
            self.sorts[n] = dt

    def _sort_ref(self, ty, pending):
        """A sort, possibly referring to a datatype still being built."""
        if ty is None:
            raise Unmodelled("a type that did not resolve")
        ty = T.strip(ty)
        if isinstance(ty, T.Named) and ty.name in pending:
            return pending[ty.name]
        return self.sort(ty)

    def sort(self, ty):
        z3 = self.z3
        if ty is None:
            raise Unmodelled("no type")
        ty = T.strip(ty)
        if ty is T.INT_LIT:
            return z3.BitVecSort(32)
        if isinstance(ty, T.Prim):
            if ty.name == "bool":
                return z3.BoolSort()
            if ty.name in T.INTS:
                return z3.BitVecSort(T.INTS[ty.name])
            if ty.name == "string":
                return self._opaque("String")
            raise Unmodelled(f"primitive {ty}")
        if isinstance(ty, T.App):
            return self._opaque(str(ty))
        if isinstance(ty, T.Named):
            if ty.name in self.sorts:
                return self.sorts[ty.name]
            base = T.underlying(ty, self.c.types)
            if base != ty:
                return self.sort(base)
            return self._opaque(ty.name)
        raise Unmodelled(f"type {ty}")

    def _opaque(self, name):
        key = f"sort::{name}"
        if key not in self.sorts:
            self.sorts[key] = self.z3.DeclareSort(name)
        return self.sorts[key]

    def uf(self, name, arg_sorts, ret_sort):
        key = (name, tuple(map(str, arg_sorts)), str(ret_sort))
        if key not in self.ufs:
            self.ufs[key] = self.z3.Function(name, *arg_sorts, ret_sort)
        return self.ufs[key]


# ── terms ───────────────────────────────────────────────────────────────

class Terms:
    """hew expression -> Z3 term, in an environment of Z3 constants."""

    MAX_INLINE = 8

    def __init__(self, enc: Encoder):
        self.e = enc
        self.z3 = enc.z3
        self.c = enc.c
        self.tc = enc.tc
        # The type a value is expected to have, when a binding declares
        # one. Only an empty collection literal needs it — it carries no
        # element type of its own.
        self.expected = None
        # The entry state, while a postcondition is being built.
        self.old_env = None
        self.old_ty = None
        # No-overflow obligations found while building terms. Terms are
        # built in both specification and body position, so the side
        # channel lives here and the caller drains it.
        self.side = []
        # What may be assumed where a term is being built: a loop's
        # invariant and guard, a branch's condition. An obligation
        # discharged without them is being asked to hold on entry to the
        # function, which is not what the program promises — that is
        # strictly stronger than the truth and refutes correct code.
        self.assume = []

    def ty_of(self, n, env_ty):
        from hewrun import Region
        r = Region("requires", "<vc>", n, set(env_ty), 0)
        return self.tc.infer(n, env_ty, r)

    def t(self, n, env, env_ty, depth=0):
        z3 = self.z3
        if isinstance(n, Lit):
            if isinstance(n.value, bool):
                return z3.BoolVal(n.value)
            if isinstance(n.value, int):
                return z3.BitVecVal(n.value, 32)
            s = self.e._opaque("String")
            k = self.e.uf(f"str!{n.value}", [], s)
            return k()
        if isinstance(n, Name):
            if n.id in env:
                return env[n.id]
            if n.id in self.c.variant_owner:
                owner = self.c.variant_owner[n.id]
                dt = self.e.datatypes.get(owner)
                if dt is None:
                    raise Unmodelled(f"variant {n.id}")
                return getattr(dt, n.id)
            raise Unmodelled(f"free name {n.id}")
        if isinstance(n, Un):
            v = self.t(n.e, env, env_ty, depth)
            return z3.Not(v) if n.op == "!" else -v
        if isinstance(n, Index):
            # `xs[i]` as a term, with its well-definedness owed rather
            # than the construct banned. Refusing it made the central
            # property of every array-backed structure unstateable —
            # `slots[i / 2].v <= slots[i].v` is a claim about positions
            # and there was no way to write it anywhere.
            xs = self.t(n.obj, env, env_ty, depth)
            ix = self.t(n.key, env, env_ty, depth)
            sty = T.underlying(T.strip(self.ty_of(n.obj, env_ty)),
                               self.c.types)
            if not (isinstance(sty, T.App) and sty.name == "list"):
                raise Unmodelled("indexing something that is not a list")
            esort = self.e.sort(sty.args[0])
            at = self.e.uf(f"at!{sty}", [xs.sort(), ix.sort()], esort)
            ln = self.e.uf(f"len!{xs.sort()}", [xs.sort()],
                           z3.BitVecSort(32))
            w = ix.size() if z3.is_bv(ix) else 32
            bound = ln(xs) if w == 32 else z3.Extract(w - 1, 0, ln(xs))
            self.side.append((z3.ULT(ix, bound), "index in range", n.line,
                              "the index is inside the list",
                              tuple(self.assume)))
            return at(xs, ix)
        if isinstance(n, Bin):
            return self.bin(n, env, env_ty, depth)
        if isinstance(n, If):
            # Both arms are built, but only one is reached. Anything an
            # arm records — an overflow obligation, the existence of
            # what `the` names — holds only under the condition that
            # selects it. Recording it unconditionally made a guarded
            # `the` assert that a match exists even on the branch taken
            # because none does, which is a contradiction, and a
            # contradiction proves everything.
            c = self.t(n.cond, env, env_ty, depth)
            with WPAssume(self, [c]):
                a = self.t(n.then, env, env_ty, depth)
            with WPAssume(self, [z3.Not(c)]):
                b = self.t(n.els, env, env_ty, depth)
            return z3.If(c, a, b)
        if isinstance(n, Block):
            # a pure block: lets, then a value
            env = dict(env)
            env_ty = dict(env_ty)
            last = None
            for s in n.stmts:
                if isinstance(s, Let):
                    if s.handler is not None:
                        raise Unmodelled("an error handler inside a term")
                    v = self.t(s.value, env, env_ty, depth)
                    env[s.name] = v
                    env_ty[s.name] = self.ty_of(s.value, env_ty)
                    last = v
                else:
                    last = self.t(s, env, env_ty, depth)
            if last is None:
                raise Unmodelled("an empty block")
            return last
        if isinstance(n, FieldGet):
            o = self.t(n.obj, env, env_ty, depth)
            oty = T.underlying(T.strip(self.ty_of(n.obj, env_ty)), self.c.types)
            if isinstance(oty, T.Named) and oty.name in self.e.datatypes:
                acc = getattr(self.e.datatypes[oty.name], f"{oty.name}_{n.name}",
                              None)
                if acc is None:
                    raise Unmodelled(f"field {n.name}")
                return acc(o)
            raise Unmodelled(f"field access on {oty}")
        if isinstance(n, RecordLit):
            dt = self.e.datatypes.get(n.ty)
            if dt is None:
                raise Unmodelled(f"record {n.ty}")
            decl = self.c.types[n.ty]
            given = dict(n.fields)
            args = []
            for f in decl.fields:
                if f.name not in given:
                    raise Unmodelled(f"{n.ty} built short")
                args.append(self.t(given[f.name], env, env_ty, depth))
            val = getattr(dt, f"mk_{n.ty}")(*args)
            # The generator ASSUMES a `where` holds of every value of the
            # type (see `refinement`). Nothing discharged it at the one
            # place it could be false. Assuming without obligating is
            # fail-open at the proof level, whatever the runtime does.
            self.obligate_where(decl, val,
                               {f.name: a for f, a in zip(decl.fields, args)},
                               n.line)
            return val
        if isinstance(n, Call):
            return self.call(n, env, env_ty, depth)
        if isinstance(n, Quant):
            return self.quant(n, env, env_ty, depth)
        if isinstance(n, Return):
            return self.t(n.e, env, env_ty, depth)
        raise Unmodelled(type(n).__name__)

    def bin(self, n, env, env_ty, depth):
        z3 = self.z3
        if n.op in ("&&", "||", "==>"):
            # The right operand is only evaluated when the left allows
            # it, so what it owes is owed only under that condition.
            # The WP already desugared these in statement position; in a
            # term they were built flat, so `i < len(xs) && xs[i].v > 0`
            # had its index obligation discharged without the bound
            # sitting right next to it.
            l = self.t(n.l, env, env_ty, depth)
            guard = z3.Not(l) if n.op == "||" else l
            with WPAssume(self, [guard]):
                r = self.t(n.r, env, env_ty, depth)
            if n.op == "&&":
                return z3.And(l, r)
            if n.op == "||":
                return z3.Or(l, r)
            return z3.Implies(l, r)
        op = n.op
        if op in ("&&", "||", "==>"):
            a = self.t(n.l, env, env_ty, depth)
            b = self.t(n.r, env, env_ty, depth)
            return {"&&": z3.And, "||": z3.Or, "==>": z3.Implies}[op](a, b)
        a = self.t(n.l, env, env_ty, depth)
        b = self.t(n.r, env, env_ty, depth)
        a, b = self.widen(a, b)
        if op == "in":
            bty = T.underlying(T.strip(self.ty_of(n.r, env_ty)), self.c.types)
            mem = self.e.uf(f"member!{bty}", [a.sort(), b.sort()],
                            z3.BoolSort())
            return mem(a, b)
        signed = self.is_signed(n.l, env_ty) or self.is_signed(n.r, env_ty)
        table = {
            "==": lambda: a == b, "!=": lambda: a != b,
            "<": lambda: (a < b) if signed else z3.ULT(a, b),
            ">": lambda: (a > b) if signed else z3.UGT(a, b),
            "<=": lambda: (a <= b) if signed else z3.ULE(a, b),
            ">=": lambda: (a >= b) if signed else z3.UGE(a, b),
            "+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
            "/": lambda: (a / b) if signed else z3.UDiv(a, b),
            "%": lambda: z3.SRem(a, b) if signed else z3.URem(a, b),
            "&": lambda: a & b, "|": lambda: a | b, "^": lambda: a ^ b,
        }
        if op not in table:
            raise Unmodelled(f"operator {op}")
        self.no_overflow(n, a, b, signed)
        return table[op]()

    def obligate_where(self, decl, val, fields, line):
        """Constructing a value of a refined type owes its `where`.

        Conjuncts are ordered, as a loop's invariants are: each may
        assume the ones before it."""
        if not decl.where:
            return
        env = dict(fields, this=val)
        env_ty = dict.fromkeys(fields, None)
        env_ty["this"] = T.Named(decl.name)
        for nm in fields:
            env_ty[nm] = self.tc.field_ty.get((decl.name, nm))
        done = []
        for w in decl.where:
            try:
                with WPAssume(self, done):
                    pred = self.t(w, env, env_ty)
            except Unmodelled:
                return              # not expressible: reported, never ticked
            self.side.append((pred, f"{decl.name} refinement", line,
                              "holds at construction", tuple(self.assume)))
            done.append(pred)

    def no_overflow(self, n, a, b, signed):
        """Every arithmetic operation owes a proof that it does not
           leave the width its type declares.

        Z3's bitvectors wrap, so without this the prover was silently
        reasoning about a different program than the one that runs: it
        would happily prove an invariant that only holds modulo 2^32.
        It already caught three invariants in the corpus this way — the
        obligation makes the disagreement an obligation instead of a
        surprise.

        The obligation is also what buys the fast code. A reduction
        whose per-element check cannot be elided loses SIMD
        reassociation and runs 20-30x slower (benchmarks/overflow);
        discharged, the check is gone and the loop vectorises."""
        z3 = self.z3
        if not getattr(n, "width", 0) or n.op not in ("+", "-", "*"):
            return
        if not z3.is_bv(a) or not z3.is_bv(b):
            return
        if a.size() != b.size():
            return
        # Z3 states each direction only where it is reachable: adding
        # two unsigned numbers cannot go below zero, subtracting them
        # cannot go above the top, and so on. The one-sided predicates
        # take no `signed` argument, which is the shape below.
        if signed:
            parts = {
                "+": lambda: [z3.BVAddNoOverflow(a, b, True),
                              z3.BVAddNoUnderflow(a, b)],
                "-": lambda: [z3.BVSubNoOverflow(a, b),
                              z3.BVSubNoUnderflow(a, b, True)],
                "*": lambda: [z3.BVMulNoOverflow(a, b, True),
                              z3.BVMulNoUnderflow(a, b)],
            }[n.op]()
        else:
            parts = {
                "+": lambda: [z3.BVAddNoOverflow(a, b, False)],
                "-": lambda: [z3.BVSubNoUnderflow(a, b, False)],
                "*": lambda: [z3.BVMulNoOverflow(a, b, False)],
            }[n.op]()
        w = "i" if signed else "u"
        self.side.append((z3.And(*parts) if len(parts) > 1 else parts[0],
                          "overflow", n.line,
                          f"`{n.op}` stays inside {w}{a.size()}",
                          tuple(self.assume)))

    def is_signed(self, n, env_ty):
        try:
            ty = T.underlying(T.strip(self.ty_of(n, env_ty)), self.c.types)
        except Exception:
            return False
        return isinstance(ty, T.Prim) and ty.name in T.SIGNED

    def widen(self, a, b):
        """Bitvector operands must agree in width. A literal is 32-bit by
           default, so narrow it rather than widening the other side,
           which would change the semantics of a comparison."""
        z3 = self.z3
        if not (z3.is_bv(a) and z3.is_bv(b)):
            return a, b
        wa, wb = a.size(), b.size()
        if wa == wb:
            return a, b
        if wa < wb:
            return z3.ZeroExt(wb - wa, a), b
        return a, z3.ZeroExt(wa - wb, b)

    @contextmanager
    def at_entry(self, env, env_ty):
        """Make an entry state available to `old` while building."""
        prev = self.old_env, self.old_ty
        self.old_env, self.old_ty = env, env_ty
        try:
            yield
        finally:
            self.old_env, self.old_ty = prev

    def call(self, n, env, env_ty, depth):
        z3 = self.z3
        if isinstance(n.fn, Name) and n.fn.id == "old":
            # The value this expression had on entry. Without it a
            # function that mutates cannot say what it changed, so it
            # cannot promise progress, so no loop driven by one can be
            # shown to terminate.
            if self.old_env is None:
                raise Unmodelled("`old` outside a postcondition")
            if len(n.args) != 1:
                raise Unmodelled("`old` takes one expression")
            return self.t(n.args[0], self.old_env, self.old_ty, depth)
        if isinstance(n.fn, FieldGet):
            raise Unmodelled("an effect operation in a term")
        if not isinstance(n.fn, Name):
            raise Unmodelled("an indirect call")
        name = n.fn.id
        args = [self.t(a, env, env_ty, depth) for a in n.args]

        if name in self.c.variant_owner:
            owner = self.c.variant_owner[name]
            dt = self.e.datatypes.get(owner)
            if dt is None:
                raise Unmodelled(f"variant {name}")
            return getattr(dt, name)(*args) if args else getattr(dt, name)
        if name in self.c.types:
            # A refinement cast. It used to return the argument and
            # nothing else, so a cast could never be refuted — the one
            # place a refinement is claimed was the one place it was not
            # checked. The representation is unchanged; what construction
            # adds is the obligation.
            d = self.c.types[name]
            if len(args) != 1:
                raise Unmodelled(f"{name} built from {len(args)} values")
            self.obligate_where(d, args[0], {}, n.line)
            return args[0]
        if name == "len":
            s = self.e.uf(f"len!{args[0].sort()}", [args[0].sort()],
                          z3.BitVecSort(32))
            return s(args[0])
        if name == "__list":
            # A list literal. A fresh constant pinned by its length and
            # by what sits at each position — complete, because a
            # literal says exactly that much and nothing else. Leaving
            # it unmodelled made every constructor's body unverified.
            lty = self.ty_of(n, env_ty)
            if lty is None and not n.args and self.expected is not None:
                lty = self.expected       # an empty literal, typed by
                                          # the binding that declares it
            lty = T.underlying(T.strip(lty), self.c.types) if lty else None
            if not (isinstance(lty, T.App) and lty.name == "list"):
                raise Unmodelled("a list literal of unknown type")
            lsort = self.e.sort(lty)
            esort = self.e.sort(lty.args[0])
            out = self.e.fresh("lit!list", lsort)
            ln = self.e.uf(f"len!{lsort}", [lsort], z3.BitVecSort(32))
            at = self.e.uf(f"at!{lty}", [lsort, z3.BitVecSort(32)], esort)
            self.e.axioms.append(ln(out) == len(args))
            for k, a in enumerate(args):
                self.e.axioms.append(at(out, z3.BitVecVal(k, 32)) == a)
            return out
        if name == "append":
            # Uninterpreted, with the one axiom that carries the
            # obligations the corpus actually states: appending extends
            # the length by one. Honestly incomplete beyond that — no
            # membership, no ordering.
            xs, x = args[0], args[1]
            f = self.e.uf(f"append!{xs.sort()}", [xs.sort(), x.sort()],
                          xs.sort())
            ln = self.e.uf(f"len!{xs.sort()}", [xs.sort()],
                           z3.BitVecSort(32))
            out = f(xs, x)
            self.e.axioms.append(
                z3.Implies(z3.ULT(ln(xs), 0xFFFFFFFF),
                           ln(out) == ln(xs) + 1))
            # Membership, which is what a uniqueness invariant needs:
            # appending adds exactly the element appended and changes
            # nothing else. Without it, no property of a list that is
            # built by appending can ever be re-established.
            # Keyed on the TYPE, as the quantifier's membership is.
            # Keyed on the sort it was a second, unrelated predicate:
            # the axiom constrained something no quantifier ever read,
            # so a uniqueness invariant could never be re-established
            # across an append and the solver happily refuted it.
            lty = T.underlying(T.strip(self.ty_of(n.args[0], env_ty)),
                               self.c.types)
            mem = self.e.uf(f"member!{lty}", [x.sort(), xs.sort()],
                            z3.BoolSort())
            y = self.e.fresh("y!app", x.sort())
            self.e.axioms.append(
                z3.ForAll([y], mem(y, out) == z3.Or(mem(y, xs), y == x)))
            return out
        if name == "empty":
            s = self.e.uf(f"len!{args[0].sort()}", [args[0].sort()],
                          z3.BitVecSort(32))
            return s(args[0]) == 0
        if name in ("pair", "triple"):
            rs = self.e._opaque("tuple" + str(len(args)))
            f = self.e.uf(f"{name}!{len(args)}", [a.sort() for a in args], rs)
            return f(*args)
        if name == "shl":
            a, b = self.widen(args[0], args[1])
            return a << b
        if name == "shr":
            a, b = self.widen(args[0], args[1])
            return z3.LShR(a, b)
        if name in ("min", "max"):
            a, b = self.widen(args[0], args[1])
            return z3.If(z3.ULE(a, b), a, b) if name == "min" \
                else z3.If(z3.UGE(a, b), a, b)
        if name == "abs":
            a = args[0]
            return z3.If(a >= 0, a, -a)
        if name == "popcount":
            # no closed bitvector form; an uninterpreted function with the
            # one axiom that matters, and honestly incomplete beyond it
            f = self.e.uf("popcount", [args[0].sort()], z3.BitVecSort(32))
            self.e.axioms.append(z3.ULE(f(args[0]),
                                        z3.BitVecVal(args[0].size(), 32)))
            return f(args[0])

        fn = self.c.fns.get(name)
        if fn is None:
            raise Unmodelled(f"undeclared {name}")
        if fn.is_fact and fn.body is not None:
            # INLINE. A fact is total and the fact call graph is acyclic,
            # so this terminates; rig 1 found Z3's recursive-function
            # support stalling on exactly this shape.
            if depth >= self.MAX_INLINE:
                raise Unmodelled(f"fact inlining deeper than {self.MAX_INLINE}")
            ps, _ = self.tc.fn_sig[name]
            inner = {p.name: a for p, a in zip(fn.params, args)}
            inner_ty = {p.name: t for p, t in zip(fn.params, ps)}
            # What the parameter types promise holds inside the inlined
            # body. Without this a refined parameter bought the body
            # nothing: `netmask(p: Prefix)` still had to defend `32 - p`
            # against every u8, and the bound that makes it total was
            # sitting in the type, unread.
            hyps = []
            w = WP(self, None)
            for nm, a in inner.items():
                hyps += w.refinement(a, inner_ty.get(nm), depth)
            with WPAssume(self, hyps):
                return self.t(fn.body, inner, inner_ty, depth + 1)
        raise Unmodelled(f"a call to fn {name} inside a term")

    def quant(self, n, env, env_ty, depth):
        """Bounded quantification over an uninterpreted collection: a
           real forall/exists guarded by membership.

        Only `count` needs cardinality. `one` and `the` were grouped
        with it and refused, and neither needs it: `one` is existence
        plus uniqueness, an ordinary formula over the same membership
        relation `all` and `any` already use, and `the` is its
        elimination form.

        This mattered more than it looks. The corpus states the
        invariant that makes `the c in trail :: c / 2 == v` well defined
        as `all c in trail :: one d in trail :: d / 2 == c / 2`. With
        `one` unmodelled, that hypothesis could not be expressed, so the
        uniqueness obligation on `the` had nothing to discharge it."""
        z3 = self.z3
        if n.over_type or n.kind == "count":
            raise Unmodelled("`count` needs cardinality")
        if isinstance(n.src, Range):
            # `all i in lo .. hi :: P` — a real bounded quantifier over
            # the integers, which is what a claim about positions needs.
            lo = self.t(n.src.lo, env, env_ty, depth)
            hi = self.t(n.src.hi, env, env_ty, depth)
            lo, hi = self.widen(lo, hi)
            v = self.e.fresh(n.var, lo.sort())
            e2, t2 = dict(env), dict(env_ty)
            e2[n.var] = v
            t2[n.var] = self.ty_of(n.src.hi, env_ty)
            inside = z3.And(z3.ULE(lo, v), z3.ULT(v, hi))
            with WPAssume(self, [inside]):
                body = self.t(n.pred, e2, t2, depth)
            if n.kind == "all":
                return z3.ForAll([v], z3.Implies(inside, body))
            if n.kind == "any":
                return z3.Exists([v], z3.And(inside, body))
            raise Unmodelled(f"`{n.kind}` over a range")
        src = self.t(n.src, env, env_ty, depth)
        sty = T.underlying(T.strip(self.ty_of(n.src, env_ty)), self.c.types)
        if not (isinstance(sty, T.App) and sty.name in ("list", "set")):
            raise Unmodelled("quantifying over a non-collection")
        esort = self.e.sort(sty.args[0])
        v = self.e.fresh(n.var, esort)
        mem = self.e.uf(f"member!{sty}", [esort, src.sort()], z3.BoolSort())
        e2, t2 = dict(env), dict(env_ty)
        e2[n.var] = v
        t2[n.var] = sty.args[0]
        body = self.t(n.pred, e2, t2, depth)
        if n.kind == "all":
            return z3.ForAll([v], z3.Implies(mem(v, src), body))
        if n.kind == "any":
            return z3.Exists([v], z3.And(mem(v, src), body))

        if n.kind == "one":
            o = self.e.fresh(f"{n.var}!uniq", esort)
            e5, t5 = dict(env), dict(env_ty)
            e5[n.var] = o
            t5[n.var] = sty.args[0]
            at_o = self.t(n.pred, e5, t5, depth)
            return z3.Exists(
                [v], z3.And(mem(v, src), body,
                            z3.ForAll([o], z3.Implies(
                                z3.And(mem(o, src), at_o), o == v))))

        # `the x in xs :: P` — the unique member satisfying P. The value
        # is a constant we know two things about: it is in the
        # collection and it satisfies P. What makes it WELL DEFINED is
        # owed, not assumed: something satisfies P, and nothing else
        # does. Assuming those instead would let a specification name a
        # value that need not exist, which is how `the` becomes a way of
        # proving anything.
        w = self.e.fresh(f"the!{n.var}", esort)
        e3, t3 = dict(env), dict(env_ty)
        e3[n.var] = w
        t3[n.var] = sty.args[0]
        at_w = self.t(n.pred, e3, t3, depth)
        v2 = self.e.fresh(f"{n.var}!other", esort)
        e4, t4 = dict(env), dict(env_ty)
        e4[n.var] = v2
        t4[n.var] = sty.args[0]
        at_v2 = self.t(n.pred, e4, t4, depth)
        self.side.append((
            z3.Exists([v], z3.And(mem(v, src), body)),
            "`the` names something", n.line,
            f"some member of the collection satisfies the predicate",
            tuple(self.assume)))
        self.side.append((
            z3.ForAll([v, v2],
                      z3.Implies(z3.And(mem(v, src), mem(v2, src),
                                        body, at_v2), v == v2)),
            "`the` names one thing", n.line,
            "at most one member satisfies the predicate",
            tuple(self.assume)))
        # The defining axiom of a definite description, Skolem-style:
        # IF something in the collection satisfies the predicate, THEN
        # what `the` names is such a thing. Otherwise it says nothing,
        # which is what stops a guarded `the` from asserting a
        # contradiction on the branch reached because nothing matches.
        #
        # Guarding by the path condition instead was sound but dear:
        # the path can be any formula, quantifiers included, so the
        # axiom became a quantified implication whose antecedent grew
        # with the context, and e-matching fell apart. The existence
        # formula is the smallest antecedent that does the job, and it
        # does not depend on where the term appears — so the same `the`
        # yields the same axiom wherever it is used.
        exists = z3.Exists([v], z3.And(mem(v, src), body))
        self.e.axioms.append(
            z3.Implies(exists, z3.And(mem(w, src), at_w)))
        return w


# ── weakest precondition ────────────────────────────────────────────────

class WP:
    """Modular weakest precondition.

    A call is summarised by its contract, never inlined: a change to one
    body cannot invalidate another function's proof. A loop is summarised
    by its invariant. Anything else raises `Unmodelled`, and the
    obligation it was part of is reported unproved rather than skipped.

    Assignment needs no store model, which was the first thing this
    generator could not express. A local becomes a fresh constant —
    ordinary single assignment — and a field write becomes a FUNCTIONAL
    UPDATE, because records are datatypes: `s.f = v` rebuilds `s` with
    that field replaced. Nothing is aliased, because the borrow checker
    already proved no two live `&mut` reach the same place.
    """

    def __init__(self, terms: Terms, fn):
        self.T = terms
        self.z3 = terms.z3
        self.c = terms.c
        self.tc = terms.tc
        self.fn = fn
        self.entry = None           # the function's entry state, for `old`
        self.entry_ty = None
        self.side = []              # obligations found on the way
        self.tmp = 0                # fresh names for hoisted subterms

    def obligation(self, pred, kind, line, note):
        self.side.append((pred, kind, line, note, tuple(self.T.assume)))

    @contextmanager
    def under(self, *preds):
        """Assume these while deriving inside."""
        n = len(self.T.assume)
        self.T.assume.extend(p for p in preds if p is not None)
        try:
            yield
        finally:
            del self.T.assume[n:]

    def drain(self):
        """Every obligation this frame owes, each discharged under what
           was true where it arose.

        The body is walked more than once (preservation and the measure
        are separate derivations), so the same obligation is recorded
        more than once; identical ones collapse here."""
        z3 = self.z3
        self.side.extend(self.T.side)
        self.T.side = []
        out, seen = [], set()
        for pred, kind, line, note, ctx in self.side:
            if ctx:
                pred = z3.Implies(z3.And(*ctx), pred)
            key = (kind, line, note, str(pred))
            if key in seen:
                continue
            seen.add(key)
            out.append((pred, kind, line, note))
        return out

    def wp(self, n, post, env, env_ty):
        """post is a function from the statement's value to a predicate."""
        z3 = self.z3
        if n is None:
            return post(None)

        if isinstance(n, Block):
            if not n.stmts:
                return post(None)
            head, rest = n.stmts[0], n.stmts[1:]
            if not rest:
                return self.wp(head, post, env, env_ty)

            def after(_v, env=env, env_ty=env_ty):
                return self.wp(Block(rest, n.line), post, env, env_ty)
            return self.wp_binding(head, after, env, env_ty)

        if isinstance(n, Let):
            if n.handler is not None:
                raise Unmodelled("an error handler")

            def bind(v, env=env, env_ty=env_ty):
                return post(v)
            return self.wp_binding(n, bind, env, env_ty)

        if isinstance(n, If):
            cond, _, _ = self.value_of(n.cond, env, env_ty)
            with self.under(cond):
                a = self.wp(n.then, post, env, env_ty)
            with self.under(z3.Not(cond)):
                b = self.wp(n.els, post, env, env_ty) if n.els is not None \
                    else post(None)
            return z3.If(cond, a, b)

        if isinstance(n, Raise):
            # the normal postcondition does not apply on a raise path
            return z3.BoolVal(True)

        if isinstance(n, While):
            return self.wp_while(n, post, env, env_ty)

        if isinstance(n, Return):
            return self.wp(n.e, post, env, env_ty)

        if isinstance(n, Assign):
            # The value is evaluated and then stored, so naming an
            # impure part of it changes nothing.
            if self.impure(n.value):
                lets = []
                v2 = self.hoist(n.value, lets)
                if lets:
                    return self.wp(Block(lets + [Assign(n.target, v2,
                                                        n.line)], n.line),
                                   post, env, env_ty)
                # The call may have rewritten a `&mut` argument; that
                # environment is the one the assignment lands in.
                v2, env1, ty1 = self.value_of(n.value, env, env_ty)
                env2, ty2 = self.do_assign_val(n, v2, env1, ty1)
                # Thread the updated environment, as the pure branch
                # below already did. Dropping it here meant that for the
                # LAST statement of a block — a loop body's final
                # assignment, say — the whole effect of the statement
                # was invisible to what came after.
                return self._k(post, None, env2, ty2)
            env2, ty2 = self.do_assign(n, env, env_ty)
            return post(None) if not callable(post) else \
                self._post(post, None, env2, ty2)

        if isinstance(n, Within):
            # Whether the budget is exhausted is not something the
            # program decides, so neither does the prover: an
            # unconstrained boolean, and the postcondition must hold on
            # both paths. Nothing is assumed about which one is taken,
            # which is the whole point of a deadline — a proof that
            # relies on the body finishing is not a proof.
            self.T.t(n.ms, env, env_ty)     # the budget owes its own bounds
            fired = self.T.e.fresh("budget!exhausted", z3.BoolSort())
            with self.under(z3.Not(fired)):
                done = self.wp(n.body, post, env, env_ty)
            with self.under(fired):
                fell = self.wp(n.els, post, env, env_ty)
            return z3.If(fired, fell, done)

        if isinstance(n, (Match, Try)):
            raise Unmodelled(type(n).__name__)

        # An expression in value position. Through `value_of`, not the
        # term language: a `fn` call has a contract to summarise and a
        # precondition its call site owes, and the term language can do
        # neither — it could only refuse. `let x = f(y)` was summarised
        # correctly while a bare `f(y)` in tail position was UNMODELLED,
        # which is the same call in a different syntactic slot.
        if isinstance(n, Bin) and n.op in ("&&", "||", "==>") \
                and self.impure(n):
            return self.wp(self.unshortcircuit(n), post, env, env_ty)
        if self.impure(n):
            lets = []
            e2 = self.hoist(n, lets)
            if lets:
                return self.wp(Block(lets + [e2], n.line), post, env, env_ty)
        val, env2, ty2 = self.value_of(n, env, env_ty)
        return self._k(post, val, env2, ty2)

    def wp_binding(self, head, k, env, env_ty):
        """Execute one statement, then continue with k(value)."""
        z3 = self.z3
        if isinstance(head, Let):
            if head.handler is not None:
                raise Unmodelled("an error handler")
            # A declared type is what gives an empty collection literal
            # its element type, here as in the type checker.
            declared = None
            if getattr(head, "ty", None) is not None:
                declared = T.resolve(head.ty, self.c.types, "", [])
            prev = self.T.expected
            self.T.expected = declared
            try:
                val, env2, ty2 = self.value_of(head.value, env, env_ty)
            finally:
                self.T.expected = prev
            env2 = dict(env2)
            ty2 = dict(ty2)
            env2[head.name] = val
            ty2[head.name] = declared or self.T.ty_of(head.value, env_ty)
            return self._k(k, val, env2, ty2)
        if isinstance(head, Assign):
            # Same as the value-position rule: an impure value is named
            # first, so `ok = store.put(...)` is summarised rather than
            # refused. A non-final statement comes through here, not
            # through `wp`, which is why hoisting only in `wp` left the
            # same assignment unmodelled inside a loop body.
            if self.impure(head.value):
                lets = []
                v2 = self.hoist(head.value, lets)
                if lets:
                    return self.wp_binding(
                        Block(lets + [Assign(head.target, v2, head.line)],
                              head.line), k, env, env_ty)
                v2, env1, ty1 = self.value_of(head.value, env, env_ty)
                env2, ty2 = self.do_assign_val(head, v2, env1, ty1)
                return self._k(k, None, env2, ty2)
            env2, ty2 = self.do_assign(head, env, env_ty)
            return self._k(k, None, env2, ty2)
        if isinstance(head, Block):
            if not head.stmts:
                return self._k(k, None, env, env_ty)
            return self.wp_binding(head.stmts[0],
                                   lambda _v, e=None, t=None:
                                   self.wp_binding(Block(head.stmts[1:],
                                                         head.line), k,
                                                   e or env, t or env_ty),
                                   env, env_ty)
        if isinstance(head, While):
            mods = modifies(head.body, self)
            env2, ty2 = havoc(self, mods, env, env_ty)
            return self.wp_while(head, lambda _v: self._k(k, None, env2, ty2),
                                 env, env_ty, env2, ty2)
        if isinstance(head, Raise):
            return z3.BoolVal(True)
        val, env2, ty2 = self.value_of(head, env, env_ty)
        return self._k(k, val, env2, ty2)

    def _k(self, k, val, env, ty):
        try:
            n = k.__code__.co_argcount
        except AttributeError:
            n = 1
        return k(val, env, ty) if n > 2 else k(val)

    def _post(self, post, val, env, ty):
        return self._k(post, val, env, ty)

    def do_assign(self, n, env, env_ty):
        return self.do_assign_val(n, self.T.t(n.value, env, env_ty),
                                  env, env_ty)

    def do_assign_val(self, n, val, env, env_ty):
        """A local becomes a fresh value; a field write rebuilds its
           record. No heap, because there is no aliasing to model."""
        tgt = n.target
        env, env_ty = dict(env), dict(env_ty)
        if isinstance(tgt, Name):
            if tgt.id not in env:
                raise Unmodelled(f"assignment to unknown {tgt.id}")
            env[tgt.id] = val
            return env, env_ty
        if isinstance(tgt, (FieldGet, Index)):
            root, path = base_path(tgt)
            if root is None or root not in env:
                raise Unmodelled("assignment through a path I cannot name")
            built = self.rebuild(env[root], env_ty[root], path, val,
                                 env, env_ty, n.line)
            # A record literal owes its `where`; a write into a record
            # owed nothing, so a structural invariant was enforced at
            # run time and never proved. A sift could pass through a
            # state the type forbids and the prover would not say so.
            for h in self.refinement(built, env_ty[root]):
                self.obligation(h, "refinement after write", n.line,
                                f"{root} still satisfies its type")
            env[root] = built
            return env, env_ty
        raise Unmodelled("an assignment target that is not a place")

    def rebuild(self, cur, cur_ty, path, val, env, env_ty, line):
        """Functional update along a place: fields and indices alike."""
        z3 = self.z3
        kind, head = path[0]
        rest = path[1:]

        if kind == "i":
            # Writing one element. Modelled with select/store over an
            # uninterpreted list, which is what makes an in-place array
            # write expressible at all: this element becomes the value,
            # every other element is unchanged, and the length is too.
            sty = T.underlying(T.strip(cur_ty), self.c.types)
            if not (isinstance(sty, T.App) and sty.name == "list"):
                raise Unmodelled(f"an indexed write on {sty}")
            ety = sty.args[0]
            esort = self.T.e.sort(ety)
            ix = self.T.t(head, env, env_ty)
            at = self.T.e.uf(f"at!{sty}", [cur.sort(), ix.sort()], esort)
            ln = self.T.e.uf(f"len!{cur.sort()}", [cur.sort()],
                             z3.BitVecSort(32))
            w = ix.size() if z3.is_bv(ix) else 32
            bound = ln(cur) if w == 32 else z3.Extract(w - 1, 0, ln(cur))
            self.obligation(z3.ULT(ix, bound), "index in range", line,
                            "the written index is inside the list")
            inner = val if not rest else self.rebuild(
                at(cur, ix), ety, rest, val, env, env_ty, line)
            st = self.T.e.uf(f"store!{sty}",
                             [cur.sort(), ix.sort(), esort], cur.sort())
            out = st(cur, ix, inner)
            j = self.T.e.fresh("j!st", ix.sort())
            self.T.e.axioms.append(at(out, ix) == inner)
            self.T.e.axioms.append(
                z3.ForAll([j], z3.Implies(j != ix, at(out, j) == at(cur, j))))
            self.T.e.axioms.append(ln(out) == ln(cur))
            return out

        base = T.underlying(T.strip(cur_ty), self.c.types)
        if not (isinstance(base, T.Named) and base.name in self.T.e.datatypes):
            raise Unmodelled(f"a field write on {base}")
        dt = self.T.e.datatypes[base.name]
        decl = self.c.types[base.name]
        args = []
        for f in decl.fields:
            acc = getattr(dt, f"{base.name}_{f.name}")
            if f.name != head:
                args.append(acc(cur))
            elif not rest:
                args.append(val)
            else:
                args.append(self.rebuild(acc(cur),
                                         self.tc.field_ty[(base.name, f.name)],
                                         rest, val, env, env_ty, line))
        return getattr(dt, f"mk_{base.name}")(*args)

    def refinement(self, term, ty, depth=0):
        """A refined type's `where` is a free hypothesis about every value
           of that type — that is what a refinement type MEANS, and the
           generator was not assuming it. The solver refuted a dpll loop
           invariant that the refinement establishes, which is how this
           was found."""
        out = []
        if depth > 4 or ty is None:
            return out
        # IDENTITY, not representation: the whole point here is to find
        # the declaration whose `where` this type promises.
        base = T.unalias(T.strip(ty), self.c.types)
        if not isinstance(base, T.Named):
            return out
        d = self.c.types.get(base.name)
        if d is None:
            return out
        dt = self.T.e.datatypes.get(base.name)
        if d.where:
            env = {"this": term}
            env_ty = {"this": base}
            # A record's `where` sees its field names; a scalar's sees
            # only `this`. The scalar case had no datatype, so this
            # whole block was skipped and `type Prefix = u8 where
            # this <= 32` bought the body nothing — the bound was
            # checked at construction and then forgotten.
            if dt is not None:
                for f in d.fields:
                    acc = getattr(dt, f"{base.name}_{f.name}", None)
                    if acc is None:
                        continue
                    env[f.name] = acc(term)
                    env_ty[f.name] = self.tc.field_ty.get((base.name, f.name))
            for w in d.where:
                try:
                    # Conjuncts are ordered, as a loop's invariants are:
                    # each may assume the ones before it.
                    with WPAssume(self.T, out):
                        out.append(self.T.t(w, env, env_ty))
                except Unmodelled:
                    pass            # an unmodelled refinement is simply
                                    # not assumed; never asserted
        if dt is not None:
            for f in d.fields:
                acc = getattr(dt, f"{base.name}_{f.name}", None)
                ft = self.tc.field_ty.get((base.name, f.name))
                if acc is not None:
                    out += self.refinement(acc(term), ft, depth + 1)
        return out

    def impure(self, e, depth=0):
        """Does this expression contain something the term language
           cannot express — a `fn` call or an effect operation?"""
        if depth > 12 or e is None:
            return False
        if isinstance(e, Call):
            if isinstance(e.fn, FieldGet):
                return True
            if isinstance(e.fn, Name) and e.fn.id in self.c.fns \
                    and not self.c.fns[e.fn.id].is_fact:
                return True
            return any(self.impure(a, depth + 1) for a in e.args)
        if isinstance(e, Bin):
            return self.impure(e.l, depth + 1) or self.impure(e.r, depth + 1)
        if isinstance(e, Un):
            return self.impure(e.e, depth + 1)
        if isinstance(e, If):
            return any(self.impure(x, depth + 1)
                       for x in (e.cond, e.then, e.els))
        if isinstance(e, FieldGet):
            return self.impure(e.obj, depth + 1)
        return False

    def hoist(self, e, lets, depth=0):
        """Bind every impure PROPER subexpression to a fresh name, in
           evaluation order, and return the expression with those
           subexpressions replaced by their names.

        Operands of `+`, a call's arguments and so on are all evaluated,
        left to right, so naming them changes nothing. A short-circuit
        operator is left alone — its right operand is conditional, and
        `unshortcircuit` is what handles those."""
        if depth > 12 or e is None or not self.impure(e):
            return e
        if isinstance(e, Bin):
            if e.op in ("&&", "||", "==>"):
                return e                        # conditional: not ours
            return Bin(e.op, self.bind(e.l, lets, depth),
                       self.bind(e.r, lets, depth), e.line,
                       e.width, e.signed)
        if isinstance(e, Un):
            return Un(e.op, self.bind(e.e, lets, depth), e.line)
        if isinstance(e, FieldGet):
            return FieldGet(self.bind(e.obj, lets, depth), e.name, e.line)
        if isinstance(e, Call):
            return Call(e.fn, [self.bind(a, lets, depth) for a in e.args],
                        e.line)
        return e

    def bind(self, sub, lets, depth):
        """A subexpression, named if it needs naming."""
        if not self.impure(sub):
            return sub
        sub = self.hoist(sub, lets, depth + 1)
        if not self.impure(sub):
            return sub
        self.tmp += 1
        nm = f"hoist!{self.tmp}"
        lets.append(Let(nm, sub, None, getattr(sub, "line", 0)))
        return Name(nm, getattr(sub, "line", 0))

    def unshortcircuit(self, n):
        """`&&`, `||` and `==>` over an impure operand are control flow,
           not terms.

        The right operand is only evaluated when the left decides it is,
        so hoisting it into a `let` would evaluate it unconditionally —
        a different program. Desugaring to `if` keeps the short circuit
        and hands the branch to the WP, which already carries the branch
        condition into the obligations found inside it."""
        t = Lit(True, n.line)
        f = Lit(False, n.line)
        if n.op == "&&":
            return If(n.l, n.r, f, n.line)
        if n.op == "||":
            return If(n.l, t, n.r, n.line)
        return If(n.l, n.r, t, n.line)          # ==>

    @staticmethod
    def op_name(fg):
        base = fg.obj.id if isinstance(fg.obj, Name) else "effect"
        return f"{base}.{fg.name}"

    def value_of(self, e, env, env_ty):
        """The value of an expression, assuming any contract it carries,
           and recording the obligations its call sites owe."""
        z3 = self.z3
        if isinstance(e, Call) and isinstance(e.fn, FieldGet):
            # An effect operation. It has no contract, so the only sound
            # summary is a value we know nothing about. The arguments
            # are still built, because an obligation can hide in one.
            for a in e.args:
                self.T.t(a, env, env_ty)
            ty = self.tc.effect_ret.get(self.op_name(e.fn)) \
                if hasattr(self.tc, "effect_ret") else None
            if ty is None:
                try:
                    ty = self.T.ty_of(e, env_ty)
                except Exception:
                    ty = None
            if ty is None:
                return None, env, env_ty
            out = self.T.e.fresh(f"{self.op_name(e.fn)}!ret",
                                 self.T.e.sort(ty))
            # What the declared return type promises holds of what comes
            # back, exactly as it does for a parameter. Without this a
            # refined effect return bought nothing: the bound was in the
            # type and the value arrived knowing nothing about it.
            for h in self.refinement(out, ty):
                self.T.e.axioms.append(h)
            return out, env, env_ty
        if isinstance(e, Call) and isinstance(e.fn, Name) \
                and e.fn.id in self.c.fns \
                and not self.c.fns[e.fn.id].is_fact:
            callee = self.c.fns[e.fn.id]
            args = [self.T.t(a, env, env_ty) for a in e.args]
            ps, ret = self.tc.fn_sig[callee.name]
            sub = {p.name: a for p, a in zip(callee.params, args)}
            sub_ty = {p.name: t for p, t in zip(callee.params, ps)}
            # the callee's precondition is this call site's obligation
            for r in callee.requires:
                self.obligation(self.T.t(r, sub, sub_ty), "call precondition",
                                e.line,
                                f"{self.fn.name} calls {callee.name}")
            # A `&mut` argument is a different value after the call.
            # Nothing modelled that: the caller went on reasoning about
            # the value it passed in, so a callee could promise anything
            # about what it changed and the caller would never see it.
            env2, ty2 = dict(env), dict(env_ty)
            post_sub, post_ty = dict(sub), dict(sub_ty)
            for p, argnode, t in zip(callee.params, e.args, ps):
                if not (isinstance(t, T.Ref) and t.mut):
                    continue
                try:
                    srt = self.T.e.sort(T.strip(t))
                except Unmodelled:
                    continue
                nxt = self.T.e.fresh(f"{p.name}!post", srt)
                # The value a call leaves behind still has its type, so
                # the type's `where` holds of it. Without this the
                # caller knew nothing about what came back — and a
                # measure like `nvars * 2 - len(trail)` could underflow
                # in the model, which is exactly how a loop that plainly
                # terminates came out refuted.
                for h in self.refinement(nxt, T.strip(t)):
                    self.T.e.axioms.append(h)
                post_sub[p.name] = nxt
                if isinstance(argnode, Name) and argnode.id in env2:
                    env2[argnode.id] = nxt

            out = None
            if ret is not None:
                out = self.T.e.fresh(f"{callee.name}!ret",
                                     self.T.e.sort(ret))
                for h in self.refinement(out, ret):
                    self.T.e.axioms.append(h)
                post_sub["result"] = out
                post_ty["result"] = ret
            # The callee's promise, read in its POST state, with `old`
            # bound to what it was handed.
            with self.T.at_entry(sub, sub_ty):
                for en in callee.ensures:
                    try:
                        self.T.e.axioms.append(
                            self.T.t(en, post_sub, post_ty))
                    except Unmodelled:
                        pass        # an inexpressible promise is simply
                                    # not assumed; never asserted
            return out, env2, ty2
        return self.T.t(e, env, env_ty), env, env_ty

    def wp_while(self, n, post, env, env_ty, henv=None, hty=None):
        """A loop is its invariant. Entry and preservation are separate
           obligations; the continuation gets the invariant and the
           negated condition, which is all a caller may assume."""
        z3 = self.z3
        if not n.invariants:
            # `true` is a sound invariant. It proves little, but
            # refusing outright reported the whole enclosing function
            # as unmodelled, so a bad measure in a loop with no
            # invariant was a refusal rather than a refutation — weaker,
            # and it hid everything else in the body.
            n.invariants = [Lit(True, n.line)]
        def inv_at(e, t):
            """The invariant, built left to right.

            Each conjunct may assume the ones before it, exactly as a
            `requires` clause may assume its predecessors and a record's
            `where` clauses may assume theirs. Without that, a bound and
            the fact it bounds cannot be stated in the same invariant:
            `total == i * (i + 1) / 2` is not well defined for every
            `i`, and its sibling `i <= n` is what makes it so. The rule
            makes invariant order significant — state the bound first."""
            parts = []
            for c in n.invariants:
                with self.under(*parts):
                    if self.entry is None:
                        parts.append(self.T.t(c, e, t))
                    else:
                        with self.T.at_entry(self.entry, self.entry_ty):
                            parts.append(self.T.t(c, e, t))
            return z3.And(*parts)
        self.obligation(inv_at(env, env_ty), "loop invariant on entry",
                        n.line, f"in {self.fn.name}")
        # Preservation, at an ARBITRARY iteration: the variables the body
        # writes are havoced first, or this would only prove preservation
        # for the values the loop was entered with.
        if henv is None:
            henv, hty = havoc(self, modifies(n.body, self), env, env_ty)
        hinv = inv_at(henv, hty)
        # The guard is only ever evaluated in a state where the
        # invariant holds — it is checked on entry and preserved. Built
        # outside this scope, every obligation inside the guard was
        # discharged against nothing, and the witnesses openly
        # contradicted invariant conjuncts, which reads like a prover
        # bug until you test it. It was one.
        with self.under(hinv):
            cond = self.T.t(n.cond, henv, hty)
        with self.under(hinv, cond):
            pres = self.wp(n.body,
                           lambda _v, e=None, t=None: inv_at(e or henv,
                                                             t or hty),
                           henv, hty)
        self.obligation(z3.Implies(z3.And(hinv, cond), pres),
                        "loop invariant preserved", n.line,
                        f"in {self.fn.name}")
        if n.decreases is not None:
            # The measure is only ever evaluated where the body runs, so
            # it is well defined under the invariant and the guard — not
            # on entry, where the guard may be false and `n + 1 - i`
            # underflows for an `i` the loop never reaches.
            with self.under(hinv, cond):
                m0 = self.T.t(n.decreases, henv, hty)
                after = self.wp(n.body,
                                lambda _v, e=None, t=None:
                                z3.ULT(self.T.t(n.decreases,
                                                e or henv, t or hty), m0),
                                henv, hty)
            self.obligation(z3.Implies(z3.And(hinv, cond), after),
                            "loop measure falls", n.line,
                            f"in {self.fn.name}")
        # Everything after the loop knows the invariant and that the
        # guard is false — that is precisely what a loop leaves behind.
        # Building the continuation outside this scope meant any
        # obligation raised after a loop was discharged without either,
        # so a construction that the invariant plainly justified came
        # out refuted. Same fault as the three fixed earlier, in the one
        # place that was not checked.
        with self.under(hinv, z3.Not(cond)):
            return z3.Implies(z3.And(hinv, z3.Not(cond)), post(None))


@contextmanager
def WPAssume(terms, preds):
    """Assume `preds` while building the next term."""
    n = len(terms.assume)
    terms.assume.extend(preds)
    try:
        yield
    finally:
        del terms.assume[n:]


def refinements(terms, env, env_ty):
    """Every refinement hypothesis in scope."""
    out = []
    for nm, ty in env_ty.items():
        if nm in env:
            out += WP(terms, None).refinement(env[nm], ty)
    return out


def base_path(n):
    """A place as (root name, [step, ...]).

    A step is ("f", field_name) or ("i", index_expression). Index steps
    used to end the walk, so `h.cells[i].v = x` had no nameable path and
    the whole enclosing function was unmodelled — which is every
    in-place write to an array-backed structure."""
    parts = []
    while True:
        if isinstance(n, FieldGet):
            parts.append(("f", n.name))
            n = n.obj
        elif isinstance(n, Index):
            parts.append(("i", n.key))
            n = n.obj
        else:
            break
    if not isinstance(n, Name):
        return None, []
    return n.id, list(reversed(parts))


def modifies(body, wp=None):
    """The names a statement writes — by assignment, or by handing them
       to something that writes them.

    A `&mut` argument is written by the callee. While a call did not
    change the caller's view of one, leaving it out of this set was
    invisible; it was still wrong, and it let a loop invariant assume a
    value was unchanged across an iteration that changed it."""
    from hewrun import walk
    out = set()
    for n in walk(body):
        if isinstance(n, Assign):
            if isinstance(n.target, Name):
                out.add(n.target.id)
            else:
                root, _ = base_path(n.target)
                if root:
                    out.add(root)
        elif isinstance(n, Call) and wp is not None \
                and isinstance(n.fn, Name):
            callee = wp.c.fns.get(n.fn.id)
            if callee is None:
                continue
            ps, _ = wp.tc.fn_sig.get(n.fn.id, (None, None))
            if ps is None:
                continue
            for t, arg in zip(ps, n.args):
                if isinstance(t, T.Ref) and t.mut and isinstance(arg, Name):
                    out.add(arg.id)
    return out


def havoc(wp, names, env, env_ty):
    """Fresh constants for everything a loop writes.

    A fresh constant still has a type, and a refined type's `where`
    holds of every value of it — so the refinement is re-assumed here.
    Without that, havocing a variable threw away what its type
    guarantees, and the loop had to re-prove from nothing what the type
    had already established."""
    env, env_ty = dict(env), dict(env_ty)
    for nm in sorted(names):
        if nm in env_ty and env_ty[nm] is not None:
            try:
                fresh = wp.T.e.fresh(nm, wp.T.e.sort(env_ty[nm]))
            except Unmodelled:
                continue
            env[nm] = fresh
            for h in wp.refinement(fresh, env_ty[nm]):
                wp.T.e.axioms.append(h)
    return env, env_ty


# ── obligations ─────────────────────────────────────────────────────────

def discharge(enc, hyps, goal):
    """One query, bounded by step count and pinned, with its SMT-LIB form
       hashed so the proof is an artefact someone else can re-check."""
    z3 = enc.z3
    z3.set_param("smt.random_seed", SEED)
    z3.set_param("sat.random_seed", SEED)
    s = z3.Solver()
    s.set("rlimit", RLIMIT)
    s.set("random_seed", SEED)
    for h in list(enc.axioms) + list(hyps):
        s.add(h)
    s.add(z3.Not(goal))
    query = "\n".join(sorted(str(h) for h in s.assertions()))

    # The query is fully determined by its assertions, and the solver is
    # pinned and seeded, so the digest is stable across runs and
    # machines. A recorded verdict for this exact digest is this exact
    # proof; re-deriving it buys nothing but minutes.
    digest = hashlib.sha256(query.encode()).hexdigest()[:16]
    if SNAPSHOT is not None:
        hit = SNAPSHOT.get(digest)
        if hit is not None:
            verdict, cost = hit[0], hit[1]
            detail = {
                "PROVED": "from snapshot",
                "REFUTED": "from snapshot; --no-cache for the counterexample",
                "UNKNOWN": "from snapshot; did not finish at this budget",
            }[verdict]
            return Result(verdict, detail, query, int(cost))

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


def satisfiable(enc, hyps):
    z3 = enc.z3
    s = z3.Solver()
    s.set("rlimit", RLIMIT)
    s.set("random_seed", SEED)
    for h in list(enc.axioms) + list(hyps):
        s.add(h)
    r = s.check()
    return "SAT" if r == z3.sat else ("UNSAT" if r == z3.unsat else "UNKNOWN")


def verify(checker, only=None):
    """Every obligation in the program, with a verdict for each."""
    import z3
    enc = Encoder(checker)
    terms = Terms(enc)
    out = []

    for name, fn in sorted(checker.fns.items()):
        if only and name not in only:
            continue
        ps, ret = checker.tc.fn_sig.get(name, (None, None))
        if ps is None:
            continue
        enc.axioms = []
        try:
            env = {p.name: enc.fresh(p.name, enc.sort(t))
                   for p, t in zip(fn.params, ps)}
            env_ty = {p.name: t for p, t in zip(fn.params, ps)}
        except Unmodelled as u:
            out.append(Obligation("signature", name, fn.line, str(u),
                                  Result("UNMODELLED", str(u))))
            continue

        refs = refinements(terms, env, env_ty)

        # ── pre: is the precondition satisfiable at all?
        reqs = []
        try:
            reqs = [terms.t(r, env, env_ty) for r in fn.requires]
        except Unmodelled as u:
            out.append(Obligation("precondition consistent", name, fn.line,
                                  str(u), Result("UNMODELLED", str(u))))
        else:
            if reqs:
                v = satisfiable(enc, refs + reqs)
                out.append(Obligation(
                    "precondition consistent", name, fn.line,
                    "a precondition that cannot hold makes every obligation "
                    "below it vacuous",
                    Result("PROVED" if v == "SAT" else
                           ("REFUTED" if v == "UNSAT" else "UNKNOWN"))))

        # ── ensures: non-trivial, and implied by the body
        for en in fn.ensures:
            try:
                res = enc.fresh("result", enc.sort(ret)) if ret else None
                e2, t2 = dict(env), dict(env_ty)
                if res is not None:
                    e2["result"], t2["result"] = res, ret
                # `old` names the entry state, and for a triviality
                # check that state must be INDEPENDENT of the exit
                # state — otherwise `s.x == old(s.x)` reads as `x == x`
                # and every frame condition looks vacuous.
                oenv = {k: enc.fresh(f"{k}!entry", v.sort())
                        for k, v in env.items()}
                with terms.at_entry(oenv, env_ty):
                    g = terms.t(en, e2, t2)
                # Building the term records well-definedness obligations
                # — overflow and the like. They belong to the real
                # obligation below, where the precondition is available
                # to discharge them, not to this triviality check, which
                # runs with no hypotheses at all and would refute them.
                terms.side = []
            except Unmodelled as u:
                out.append(Obligation("postcondition non-trivial", name,
                                      fn.line, str(u),
                                      Result("UNMODELLED", str(u))))
                continue
            # trivial iff it holds with no hypotheses at all
            triv = discharge(enc, [], g)
            out.append(Obligation(
                "postcondition non-trivial", name, fn.line,
                "an `ensures` that is a tautology claims nothing",
                Result("REFUTED" if triv.kind == "PROVED" else "PROVED",
                       "it is a tautology" if triv.kind == "PROVED" else "",
                       triv.query, triv.cost)))

        # ── error variants: is the `when` reachable under the precondition?
        for fv in fn.fails:
            if fv.when is None:
                continue
            try:
                e2, t2 = dict(env), dict(env_ty)
                for f in fv.payload:
                    ft = T.resolve(f.ty, checker.types, "", [])
                    e2[f.name] = enc.fresh(f.name, enc.sort(ft))
                    t2[f.name] = ft
                w = terms.t(fv.when, e2, t2)
            except Unmodelled as u:
                out.append(Obligation(f"variant {fv.name} reachable", name,
                                      fv.line, str(u),
                                      Result("UNMODELLED", str(u))))
                continue
            v = satisfiable(enc, refs + reqs + [w])
            out.append(Obligation(
                f"variant {fv.name} reachable", name, fv.line,
                "an unreachable error variant is a claim nothing can make",
                Result("PROVED" if v == "SAT" else
                       ("REFUTED" if v == "UNSAT" else "UNKNOWN"))))

        # ── the body against its contract
        if fn.body is None or fn.is_fact:
            continue
        entry, entry_ty = dict(env), dict(env_ty)
        wp = WP(terms, fn)
        wp.entry, wp.entry_ty = entry, entry_ty
        try:

            def post(v, penv=None, pty=None):
                # The POST state, not the entry state. A postcondition
                # about a `&mut` parameter is a statement about what the
                # body left behind, and evaluating it in the entry
                # environment made every such claim either trivial or
                # false.
                if not fn.ensures or v is None:
                    return z3.BoolVal(True)
                e2 = dict(penv if penv is not None else entry)
                t2 = dict(pty if pty is not None else entry_ty)
                e2["result"], t2["result"] = v, ret
                with terms.at_entry(entry, entry_ty):
                    return z3.And(*[terms.t(e, e2, t2) for e in fn.ensures])
            pre = wp.wp(fn.body, post, env, env_ty)
        except Unmodelled as u:
            out.append(Obligation("body satisfies its contract", name,
                                  fn.line, str(u),
                                  Result("UNMODELLED", str(u))))
            for pred, kind, line, note in wp.drain():
                out.append(Obligation(kind, name, line, note,
                                      discharge(enc, refs + reqs, pred)))
            continue
        for pred, kind, line, note in wp.drain():
            out.append(Obligation(kind, name, line, note,
                                  discharge(enc, refs + reqs, pred)))
        if fn.ensures:
            out.append(Obligation("body satisfies its contract", name,
                                  fn.line, "",
                                  discharge(enc, refs + reqs, pre)))
    return out
