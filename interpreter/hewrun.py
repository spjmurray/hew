"""hew — checker and evaluator.

Static: effect-row containment (a call's effects must be in the caller's row),
error-row containment (a propagated variant must be in the caller's row),
clause-order (in the parser), vacuity of `requires false`, and unreachable
error variants.

Dynamic: type refinements at construction, preconditions on entry,
postconditions on exit, and the `when` condition of every raised variant.
"""
from __future__ import annotations
import bisect
from contextlib import contextmanager
from dataclasses import dataclass
from functools import partial
from typing import Any, Optional

import hewfloat
from hewast import *
from hewast import Assign, While, Within, Task, Hold, Serve, UseDecl
from hewtype import (App, FLOAT_ARITH, FLOATS, INTS, MAP_OPS, MAPS, MOST_KEYS, SIGNED, Named, Prim, Ref,
                     SEALED, TypeChecker, holds, of_std, socket, strip,
                     underlying)
from hewborrow import BorrowChecker


class HewError(Exception):
    pass


class Interrupted(Exception):
    """The inherited deadline passed, or the runtime ran out of a resource
    of its own. Not an error variant.

    `kind` is "deadline" or "depth". `within` owns a time budget and may
    catch the first; it may not catch the second, which is not its budget
    and not something an else-arm can be a fallback for.

    An error variant is something the function DECIDES to raise, with a
    `when` that must hold. An interruption is not decided: it arrives from
    outside at a safepoint and has no `when`. Conflating the two is what
    made a written `fails { }` a lie.

    Uncatchable, and that is the point rather than a limitation. A deadline
    a callee can catch and continue past is advisory, and an advisory
    deadline is a denial-of-service surface: deadlines descend with the
    call and the scheduler depends on them. For a budget you may catch,
    open one of your own with `within` — which can only ever be tighter.

    Raised at every safepoint — loop back-edge, recursive call, quantifier
    — because they are all the same event. Linear values live in the
    unwound frames are discharged on the way out, and it reaches the host
    boundary as a rejection the caller can back off on."""

    def __init__(self, msg, kind="deadline"):
        self.kind = kind
        super().__init__(msg)




class Raised(Exception):
    def __init__(self, variant, payload):
        self.variant = variant
        self.payload = payload
        super().__init__(variant)


@dataclass
class Record:
    """A record is uniquely owned. `&mut` lends it; anything else moves it."""
    ty: str
    fields: dict
    moved: bool = False

    def __repr__(self):
        inner = ", ".join(f"{k}: {v!r}" for k, v in self.fields.items())
        return f"{self.ty} {{{inner}}}"


@dataclass(eq=False)
class Held:
    """What a standing task keeps, and how to begin it again. `owned` is what
    the frame that began it owns, for as long as it does."""
    value: Record
    by: str
    args: list
    owned: list


@dataclass
class Variant:
    name: str
    payload: dict

    def __repr__(self):
        return self.name if not self.payload else f"{self.name}{self.payload}"


# ───────────────────────────────────────────────────────── static checks
#
# FAIL CLOSED. Two adversarial reviews found eleven holes and named one
# cause between them: every decision in the old checker failed open. An
# unlisted node type was allowed; a call without `?` was unchecked; a
# `match` whose owner was ambiguous returned; an edge the runtime created
# was invisible; a region nobody had listed was never visited.
#
# So nothing here is a hand-written list of places. `regions()` derives
# every executable region from the declaration dataclasses and refuses to
# run if a field it does not know about could hold code. `graph()` derives
# every edge, including the two the runtime creates and no source line
# names: constructing a value enters its type's `where`, and failing while
# holding a linear value enters its discharge. Every other check consumes
# those two, so there is one place to be wrong instead of nine.

# Regions other than "body" are specification position.
SPEC_KINDS = {"requires", "ensures", "decreases", "when", "where",
              "op_requires", "invariant", "loop_decreases", "fact"}

# The declaration fields that hold code, and which region kind each is.
# If a field outside these can hold an AST node, `regions()` errors rather
# than skipping it — that is what stopped `decreases` becoming a silent
# eighth specification position when it was added.
FN_CODE_FIELDS = {"requires", "ensures", "decreases", "fails", "body"}
TYPE_CODE_FIELDS = {"where"}
OP_CODE_FIELDS = {"requires"}


class Region:
    """A piece of executable code, its owner, and the names it may see."""
    __slots__ = ("kind", "owner", "node", "scope", "line")

    def __init__(self, kind, owner, node, scope, line):
        self.kind, self.owner, self.node = kind, owner, node
        self.scope, self.line = scope, line

    @property
    def is_spec(self):
        return self.kind in SPEC_KINDS

    def where(self):
        if self.kind == "fact":
            return f"the body of fact {self.owner}"
        if self.kind == "body":
            return f"the body of {self.owner}"
        if self.kind == "where":
            return f"the `where` on {self.owner}"
        if self.kind == "op_requires":
            return f"the `requires` on {self.owner}"
        if self.kind == "when":
            return f"a `when` in {self.owner}"
        if self.kind in ("invariant", "loop_decreases"):
            return f"a loop `{self.kind.replace('loop_', '')}` in {self.owner}"
        return f"a `{self.kind}` on {self.owner}"


class Checker:
    def __init__(self, decls, file="<hew>"):
        self.file = file
        self.decls = decls
        self.types = {d.name: d for d in decls if isinstance(d, TypeDecl)}
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        self.facts = {n: d for n, d in self.fns.items() if d.is_fact}
        self.effects = {d.name: d for d in decls if isinstance(d, EffectDecl)}
        self.errors: list[str] = []
        self.variant_owner = {}
        for t in self.types.values():
            for vn, _ in t.variants:
                self.variant_owner[vn] = t.name
        self.op_of = {}
        for e in self.effects.values():
            for op in e.ops:
                self.op_of[f"{e.name}.{op.name}"] = e.name
        self._regions = None
        self._graph, self._sccs = None, (None, None)

    def err(self, line, msg):
        m = f"{at(self.file, line)}: {msg}"
        if m not in self.errors:
            self.errors.append(m)

    # ── every executable region, derived ────────────────────────────────

    def regions(self):
        if self._regions is not None:
            return self._regions
        out = []
        for fn in self.fns.values():
            self.assert_no_unknown_code(fn, FN_CODE_FIELDS, f"fn {fn.name}")
            params = {p.name for p in fn.params}
            for r in fn.requires:
                out.append(Region("requires", fn.name, r, params, fn.line))
            for e in fn.ensures:
                out.append(Region("ensures", fn.name, e,
                                  params | {"result"}, fn.line))
            if fn.decreases is not None:
                out.append(Region("decreases", fn.name, fn.decreases,
                                  params, fn.line))
            for fv in fn.fails:
                if fv.when is not None:
                    out.append(Region("when", fn.name, fv.when,
                                      params | {f.name for f in fv.payload},
                                      fv.line))
            if fn.body is not None:
                inner = params | let_names(fn.body)
                # A fact's body IS specification position. It was region
                # kind "body", so the spec checks skipped it -- the same
                # fail-open shape as everything else in review 2.
                out.append(Region("fact" if fn.is_fact else "body",
                                  fn.name, fn.body, inner, fn.line))
                for w in each(fn.body, While):
                    for inv in w.invariants:
                        out.append(Region("invariant", fn.name, inv, inner, w.line))
                    if w.decreases is not None:
                        out.append(Region("loop_decreases", fn.name,
                                          w.decreases, inner, w.line))
        for t in self.types.values():
            self.assert_no_unknown_code(t, TYPE_CODE_FIELDS, f"type {t.name}")
            scope = {f.name for f in t.fields} | {"this"}
            for w in t.where:
                out.append(Region("where", f"type {t.name}", w, scope, t.line))
        for e in self.effects.values():
            self.assert_no_unknown_code(e, {"ops"}, f"effect {e.name}")
            for op in e.ops:
                self.assert_no_unknown_code(op, OP_CODE_FIELDS,
                                            f"{e.name}.{op.name}")
                for r in op.requires:
                    out.append(Region("op_requires", f"{e.name}.{op.name}", r,
                                      {p.name for p in op.params}, e.line))
        self._regions = out
        return out

    def assert_no_unknown_code(self, decl, known, label):
        """Anti-drift. If the grammar grows a clause that holds code, this
           fires until someone classifies it, instead of the clause quietly
           becoming a region no check visits."""
        for k, v in vars(decl).items():
            if k in known or k == "line":
                continue
            flat = []
            for x in (v if isinstance(v, list) else [v]):
                flat.extend(x if isinstance(x, tuple) else [x])
            for x in flat:
                if is_ast(x):
                    self.err(getattr(decl, "line", 0),
                             f"internal: {label} has code in field {k!r}, "
                             f"which `regions()` does not classify. Add it to "
                             f"the region enumeration before checking can be "
                             f"sound")

    # ── the call graph, including the edges the runtime creates ─────────

    def node_of_type(self, name):
        return f"type {name}"

    def graph(self):
        """name -> set of names. Nodes are functions and `type T` (a type
           whose `where` runs whenever a value of it is built)."""
        if self._graph is not None:
            return self._graph
        g = {n: set() for n in self.fns}
        for t in self.types:
            g[self.node_of_type(t)] = set()
        for r in self.regions():
            owner = r.owner if r.owner in g else None
            if owner is None:
                continue
            for n in walk(r.node):
                if isinstance(n, Call) and isinstance(n.fn, Name):
                    tgt = n.fn.id
                    if tgt in self.fns:
                        g[owner].add(tgt)
                    elif tgt in self.types:
                        # a cast re-runs the refinement
                        g[owner].add(self.node_of_type(tgt))
                if isinstance(n, RecordLit) and n.ty in self.types:
                    g[owner].add(self.node_of_type(n.ty))
                if isinstance(n, Assign) and isinstance(n.target, FieldGet):
                    # A field write re-runs that record's `where`. The type
                    # checker knows which record; before it existed this
                    # edge went to EVERY refined type, because a graph that
                    # guesses low fails open.
                    tn = getattr(self, "tc", None) and \
                        self.tc.assign_target.get(id(n))
                    if tn is not None and self.types[tn].where:
                        g[owner].add(self.node_of_type(tn))
                    elif tn is None:
                        for t2, td in self.types.items():
                            if td.where:
                                g[owner].add(self.node_of_type(t2))
        # a type's `where` is a region owned by `type T`
        for r in self.regions():
            if r.kind != "where":
                continue
            for n in walk(r.node):
                if isinstance(n, Call) and isinstance(n.fn, Name):
                    if n.fn.id in self.fns:
                        g[r.owner].add(n.fn.id)
                    elif n.fn.id in self.types:
                        g[r.owner].add(self.node_of_type(n.fn.id))
                if isinstance(n, RecordLit) and n.ty in self.types:
                    g[r.owner].add(self.node_of_type(n.ty))
        # THE EDGE NO SOURCE LINE NAMES: a frame holding a linear value
        # calls its discharge when it fails.
        for fn in self.fns.values():
            for ty in self.linear_types_owned_by(fn):
                d = self.types[ty].discharge
                if d in self.fns and d != fn.name:
                    g[fn.name].add(d)
        self._graph = g
        return g

    def linear_types_owned_by(self, fn):
        out = set()
        for p in fn.params:
            if p.ty.name.startswith("&"):
                continue          # a borrow does not own, so it discharges nothing
            t = self.types.get(p.ty.name)
            if t is not None and t.linear:
                out.add(p.ty.name)
        if fn.body is not None:
            for n in walk(fn.body):
                if isinstance(n, RecordLit):
                    t = self.types.get(n.ty)
                    if t is not None and t.linear:
                        out.add(n.ty)
        # ...and every linear type reachable THROUGH a field, which only
        # types can tell you about.
        tc = getattr(self, "tc", None)
        if tc is not None:
            for p in fn.params:
                if p.ty.name.startswith("&"):
                    continue
                out |= tc.linear_reachable(Named(p.ty.name))
        return out

    def sccs(self):
        # Kept with the graph it is of, so that one cannot outlive the other.
        g = self.graph()
        if self._sccs[0] is not g:
            self._sccs = g, self.components(g)
        return self._sccs[1]

    def components(self, g):
        idx, low, on, stack, out, c = {}, {}, set(), [], {}, [0]

        def strong(v):
            idx[v] = low[v] = c[0]
            c[0] += 1
            stack.append(v)
            on.add(v)
            for w in sorted(g.get(v, ())):
                if w not in idx:
                    strong(w)
                    low[v] = min(low[v], low[w])
                elif w in on:
                    low[v] = min(low[v], idx[w])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                for w in comp:
                    out[w] = frozenset(comp)
        for v in sorted(g):
            if v not in idx:
                strong(v)
        return out

    def recursive(self, name):
        comp = self.sccs().get(name, frozenset([name]))
        return len(comp) > 1 or name in self.graph().get(name, ())

    def reaches_backedge(self):
        """Transitive: does anything this name can reach contain a loop, a
           quantifier, or a cycle? A quantifier IS a loop — that is why it
           is a safepoint — so a specification containing one makes its
           function interruptible, however pure it looks."""
        g = self.graph()
        direct = {n: False for n in g}
        for r in self.regions():
            if r.owner in direct and any(
                    isinstance(x, (While, Quant, Within)) or
                    # The one builtin whose answer is as long as its argument.
                    isinstance(x, Call) and isinstance(x.fn, Name)
                    and x.fn.id == "keys" for x in walk(r.node)):
                direct[r.owner] = True
        for n in g:
            if self.recursive(n):
                direct[n] = True
        # fixpoint over the graph
        changed = True
        while changed:
            changed = False
            for n, outs in g.items():
                if direct[n]:
                    continue
                if any(direct.get(m, False) for m in outs):
                    direct[n] = True
                    changed = True
        return direct

    # ── the checks ──────────────────────────────────────────────────────

    def check(self):
        self.regions()                      # runs the anti-drift assertion
        # Types first: the call graph needs them. A field write re-runs
        # exactly one type's `where`, and without types the edge had to go
        # to every refined type in the program.
        self.tc = TypeChecker(self)
        for line, msg in self.tc.check():
            self.err(line, msg)
        self.check_linear_decls()
        self.check_twice()
        self.check_shadowing()
        self.check_returns()
        for fn in self.fns.values():
            self.check_fn(fn)
        self.check_kept()
        self.check_regions()
        self.check_cycles()
        self.check_interruptibility()
        self.check_types()
        for line, msg in BorrowChecker(self).check():
            self.err(line, msg)
        return self.errors

    def check_types(self):
        """Types, over the same regions as everything else. The region
           enumeration knows what is visible where, so the type checker
           does not get to invent a second answer to that question."""
        for line, msg in TypeChecker(self).check():
            self.err(line, msg)

    def check_twice(self):
        """One list may not hold a name twice. Whichever was kept, the other
           would be gone without a word."""
        def once(line, names, what):
            seen = set()
            for n in names:
                if n in seen and n != "_":
                    self.err(line, f"{what} {n!r} twice")
                seen.add(n)

        kinds = {TypeDecl: "type", FnDecl: "fn", EffectDecl: "effect"}
        for kind, word in kinds.items():
            seen = set()
            for d in self.decls:
                if isinstance(d, kind):
                    if d.name in seen:
                        self.err(d.line, f"{word} {d.name} is declared twice")
                    seen.add(d.name)
        owner = {}
        for d in self.decls:
            if isinstance(d, TypeDecl):
                once(d.line, [f.name for f in d.fields],
                     f"type {d.name} has the field")
                once(d.line, [vn for vn, _ in d.variants],
                     f"type {d.name} has the variant")
                for vn, pay in d.variants:
                    once(d.line, [f.name for f in pay], f"{vn} carries")
                    if owner.setdefault(vn, d) is not d:
                        self.err(d.line, f"{vn} is a variant of both "
                                         f"{owner[vn].name} and {d.name}")
            elif isinstance(d, EffectDecl):
                once(d.line, [op.name for op in d.ops],
                     f"effect {d.name} has the operation")
                for op in d.ops:
                    once(d.line, [f.name for f in op.params],
                         f"{d.name}.{op.name} takes")
            elif isinstance(d, FnDecl):
                once(d.line, [f.name for f in d.params], f"{d.name} takes")
                once(d.line, [v.name for v in d.fails], f"{d.name} fails with")
                for v in d.fails:
                    once(v.line, [f.name for f in v.payload],
                         f"{v.name} carries")
            for n in walk(d):
                if isinstance(n, RecordLit):
                    once(n.line, [f for f, _ in n.fields],
                         f"{d.name} gives {n.ty} the field")
                for arms in (getattr(n, "arms", None),
                             getattr(n, "handler", None)):
                    if arms:
                        once(n.line, [vn for vn, _, _ in arms],
                             f"{d.name} has an arm for")
                        for vn, binds, _ in arms:
                            once(n.line, [b[1] if isinstance(b, tuple) else b
                                          for b in binds or []],
                                 f"{d.name} unpacks {vn} into")

    def check_shadowing(self):
        for fn in self.fns.values():
            if fn.name in BUILTINS or fn.name in self.types \
                    or fn.name in self.variant_owner:
                self.err(fn.line,
                         f"{fn.kind} {fn.name} shadows a builtin, type or "
                         f"variant of the same name, which is resolved first "
                         f"and would be called instead of it")

    def check_returns(self):
        """`return e` is only another way to write a final `e`. Anywhere
           else it would not leave the function, which is what everyone
           who writes one means, so it is refused."""
        for fn in self.fns.values():
            ends, todo = set(), [fn.body]
            while todo:
                n = todo.pop()
                if isinstance(n, Return):
                    ends.add(id(n))
                elif isinstance(n, Block):
                    todo += n.stmts[-1:]
                elif isinstance(n, If) and n.els is not None:
                    todo += [n.then, n.els]
                elif isinstance(n, Match):
                    todo += [a[2] for a in n.arms]
                elif isinstance(n, Within):
                    todo += [n.body, n.els]
            for n in walk(fn):
                if isinstance(n, Return) and id(n) not in ends:
                    self.err(n.line,
                             f"{fn.name} has a `return` that is not the last "
                             f"thing it does, and it would not leave the "
                             f"function.\n"
                             f"        Make it a value: `if c {{ early }} else "
                             f"{{ the rest }}`. To leave a loop, clear a flag "
                             f"its condition tests")

    def check_linear_decls(self):
        for t in self.types.values():
            if not t.linear:
                continue
            if t.discharge is None:
                self.err(t.line,
                         f"linear type {t.name} names no discharge: add "
                         f"`discharged_by <fn>`.\n"
                         f"        A deadline can stop a function while the "
                         f"value is live, and something must release it")
            elif t.discharge not in self.fns:
                self.err(t.line,
                         f"{t.name} is discharged_by {t.discharge}, "
                         f"which is not a function")
            else:
                d = self.fns[t.discharge]
                if not d.params or d.params[0].ty.name.replace("&mut ", "") != t.name:
                    self.err(t.line,
                             f"{t.discharge} does not take a {t.name} as its "
                             f"first parameter, so it cannot discharge one")
                # A discharge MAY declare a `fails` row. It runs under the
                # unwind's grace budget, and a failure is recorded rather
                # than propagated — a checkpoint write can fail, and
                # forbidding that made checkpoint-on-interrupt unwritable.

    def check_fn(self, fn: FnDecl):
        if fn.is_fact:
            for p in fn.params:
                if p.ty.name.startswith("&mut "):
                    self.err(fn.line,
                             f"fact {fn.name} takes {p.name} by `&mut`, but a "
                             f"fact may not assign. Take it by value")
            return
        for r in fn.requires:
            if isinstance(r, Lit) and r.value is False:
                self.err(fn.line,
                         f"`requires false` in {fn.name}: precondition is "
                         f"unsatisfiable, so every obligation below it is vacuous")
        for fv in fn.fails:
            if fv.when is not None and self.contradicts(fn.requires, fv.when):
                self.err(fv.line,
                         f"error variant {fv.name} in {fn.name} is unreachable: "
                         f"its `when` is the negation of a precondition")
        if fn.body is None:
            return
        rows = {f.name for f in fn.fails}
        self.check_sealed(fn)
        self.walk_body(fn.body, fn, set(fn.uses), rows)

    def check_sealed(self, fn):
        """What stands for something the host has is made and changed by the
           library that it is in, and by nobody else."""
        if of_std(fn.name, fn.line):
            return

        def sealed(name):
            d = self.types.get(name)
            return SEALED.get(of_std(name, d.line)) if d else None
        for n in walk(fn.body):
            if isinstance(n, RecordLit) and sealed(n.ty):
                self.err(n.line, f"{fn.name} makes up a "
                                 f"{n.ty.split('$')[-1]}, which only "
                                 f"{sealed(n.ty)} can: it stands for "
                                 f"something this program does not have")
            if isinstance(n, Assign) and isinstance(n.target, FieldGet):
                t = self.tc.found.get(id(n.target.obj))
                t = strip(t) if t is not None else None
                if isinstance(t, Named) and sealed(t.name):
                    self.err(n.line, f"{fn.name} changes which "
                                     f"{t.name.split('$')[-1]} this is, and "
                                     f"it would be another's")
            if isinstance(n, Call) and isinstance(n.fn, Name) \
                    and n.fn.id in self.fns:
                by = of_std(n.fn.id, self.fns[n.fn.id].line)
                if by and by.split(".")[1].startswith("raw_"):
                    self.err(n.line, f"{fn.name} calls {n.fn.id}, which is "
                                     f"the library's own")

    def contradicts(self, reqs, when):
        for r in reqs:
            if isinstance(when, Un) and when.op == "!" and eq(when.e, r):
                return True
        return False

    def handled_calls(self, node):
        """Call nodes whose errors an enclosing `let ... else` catches."""
        out = {}
        for n in walk(node):
            if isinstance(n, Let) and n.handler is not None:
                v = n.value
                if isinstance(v, Call) and isinstance(v.fn, Name):
                    out[id(v)] = {a[0] for a in n.handler}
        return out

    def walk_body(self, body, fn, declared, rows):
        handled = self.handled_calls(body)
        for n in walk(body):
            if isinstance(n, Call) and isinstance(n.fn, Name):
                self.check_call(n, n.fn.id, fn, declared, rows,
                                handled.get(id(n), set()))
            if isinstance(n, Call) and isinstance(n.fn, FieldGet) \
                    and isinstance(n.fn.obj, Name):
                self.check_effect_use(n, f"{n.fn.obj.id}.{n.fn.name}",
                                      fn, declared)
            if isinstance(n, Raise) and n.variant not in rows:
                self.err(n.line,
                         f"{fn.name} raises {n.variant}, which is not in its "
                         f"`fails` row {sorted(rows) or '{}'}")
            if isinstance(n, Match):
                self.check_match(n, fn.name)
            if isinstance(n, Let) and n.handler is not None:
                self.check_handler(n, fn)
            if isinstance(n, Task):
                self.check_task(n)
            if isinstance(n, Hold):
                self.check_hold(n, fn, declared)
            if isinstance(n, Serve):
                self.check_serve(n, fn, declared)
            if isinstance(n, While) and any(each(n.body, Hold)):
                self.err(n.line, f"a loop in {fn.name} begins a standing task "
                                 f"each time round, and all of them last "
                                 f"until {fn.name} returns")
            if isinstance(n, Call):
                self.check_ask(n, fn, declared)

    def check_hold(self, n, fn, declared):
        """A standing task begins as a call, and begins again as the same one
           if it fails. So the call is all that it was given."""
        call = n.call
        by = self.fns.get(call.fn.id) if isinstance(call, Call) \
            and isinstance(call.fn, Name) else None
        if by is None:
            return self.err(n.line, "a line of a `hold` is a call of a "
                            "function, `name = f(x)`, and nothing else")
        why = None
        params, _ = self.tc.fn_sig[by.name]
        if any(isinstance(p, Ref) and p.mut for p in params):
            why = "writes what it is lent, and may be called again"
        elif by.fails:
            why = f"can fail with {sorted(f.name for f in by.fails)}, and " \
                  f"there would be nobody to handle that"
        elif any(self.tc.linear_reachable(p) for p in params):
            why = "takes something that has to be discharged, and may be " \
                  "called again"
        if why:
            self.err(n.line, f"{by.name} cannot begin what is held: it {why}")

    def check_serve(self, n, fn, declared):
        """Any number of these run at once, and nobody sees what they answer.
           So each is a call, whose signature says all that it can do."""
        if not any(u.split("@")[0] == "net.serve" for u in declared):
            self.err(n.line, f"{fn.name} has a `serve` without "
                             f"`uses {{ net.serve }}`")
        if "it" in {p.name for p in fn.params} | let_names(fn.body):
            self.err(n.line, f"{fn.name} has an `it` of its own, and a "
                             f"`serve` calls whoever connected that")
        for part in (n.body, n.els):
            call = part.stmts[0] if len(part.stmts) == 1 else None
            by = self.fns.get(call.fn.id) if isinstance(call, Call) \
                and isinstance(call.fn, Name) else None
            if by is None:
                self.err(n.line, "what a `serve` does is one call of a "
                                 "function, `f(it, x)`, and nothing else")
                continue
            params, ret = self.tc.fn_sig[by.name]
            who = [i for i, a in enumerate(call.args)
                   if isinstance(a, Name) and a.id == "it"]
            far = {u for u in by.uses if u.split(".")[0].split("@")[0]
                   not in ("clock", "file", "held", "io", "net")
                   or u.split("@")[0] == "net.serve"}
            why = None
            if len(who) != 1 or not all(
                    isinstance(params[i], Ref) and params[i].mut
                    for i in who):
                why = "has to be given `it`, once, as a `&mut Socket`"
            elif any(isinstance(p, Ref) and p.mut and i not in who
                     for i, p in enumerate(params)):
                why = "writes what it is lent, and others are lent it too. " \
                      "Let a `hold` keep it"
            elif any(isinstance(p, Ref) and holds(self.tc.found.get(id(a)))
                     for p, a in zip(params, call.args)):
                why = "is only a question to what is held. Ask that from a " \
                      "function"
            elif any(isinstance(x, Call) or isinstance(x, Name)
                     and x.id == "it" for i, a in enumerate(call.args)
                     if i not in who for x in walk(a)):
                why = "is given something worked out here, which would be " \
                      "once and not for each. Bind it before the `serve`"
            elif far:
                why = f"uses {sorted(far)}, and which would do so first is " \
                      f"not known"
            elif by.fails:
                why = f"can fail with {sorted(f.name for f in by.fails)}, " \
                      f"and there is nobody to handle that. Say so to `it`"
            elif any(self.tc.linear_reachable(t) for t in (*params, ret)):
                why = "takes or gives something that has to be discharged"
            if why:
                self.err(n.line, f"{by.name} cannot serve: it {why}")

    def check_ask(self, n, fn, declared):
        """A call that is lent what a standing task keeps. One at a time has
           it, so it waits for that, and says so."""
        found = [self.tc.found.get(id(a)) for a in n.args]
        by = self.fns.get(n.fn.id) if isinstance(n.fn, Name) else None
        params, ret = self.tc.fn_sig[by.name] if by else ((), None)
        kept = [i for i, (t, p) in enumerate(zip(found, params))
                if holds(t) and isinstance(p, Ref)]
        if not kept:
            return
        why = None
        if len(kept) > 1:
            why = "is lent two things that are held, and could wait for one " \
                  "with the other"
        elif any(isinstance(p, Ref) and p.mut and i not in kept
                 for i, p in enumerate(params)):
            why = "is lent something of whoever asks as well, which has " \
                  "other memory. Return it"
        elif by.fails:
            why = f"can fail with {sorted(f.name for f in by.fails)}. " \
                  f"Return what went wrong"
        elif any(self.tc.linear_reachable(t) for i, t in
                 enumerate((*params, ret)) if i not in kept):
            why = "takes or gives something that has to be discharged"
        if why:
            self.err(n.line, f"{fn.name} cannot ask {by.name}: it {why}")
        if "held.ask" not in declared:
            self.err(n.line, f"{fn.name} asks for what is held, and may wait "
                             f"for it, without `uses {{ held.ask }}`")

    def check_kept(self):
        """Where a `held` may be, and that nobody waits in a circle. Whoever
           is lent a T has it until they return. If they are given a held U,
           they may wait for that meanwhile. So no T may lead back to a T,
           and signatures say all of it."""
        tc, waits = self.tc, {}
        kept = {t.args[0] for t in tc.found.values() if holds(t)}

        def inside(t, top=True):
            t = strip(t)
            if holds(t):
                return not top or holds(strip(t.args[0]))
            return isinstance(t, App) and any(inside(a, False)
                                              for a in t.args)
        for (owner, f), t in sorted(tc.field_ty.items()):
            if holds(strip(t)) or inside(t):
                self.err(self.types[owner].line,
                         f"{owner}.{f} is held by a task, and a record may "
                         f"outlive that. Pass it as a parameter")
        for vn, ts in sorted(tc.variant_payload.items()):
            if any(holds(strip(t)) or inside(t) for t in ts):
                self.err(self.types[self.variant_owner[vn]].line,
                         f"{vn} is given what is held by a task, and may "
                         f"outlive that. Pass it as a parameter")
        for name, fn in sorted(self.fns.items()):
            params, ret = tc.fn_sig[name]
            if ret is not None and (holds(strip(ret)) or inside(ret)):
                self.err(fn.line, f"{name} returns what is held, which ends "
                                  f"when the function that began it returns")
            if any(inside(p) or isinstance(p, Ref) and holds(p.inner)
                   for p in params):
                self.err(fn.line, f"{name} takes what is held inside "
                                  f"something else. Pass it as a parameter")
            asks = [strip(p).args[0] for p in params if holds(strip(p))]
            # What begins a T is called again with the T still to be had.
            for t in {p.inner for p in params if isinstance(p, Ref)} | {ret}:
                if t in kept:
                    for u in asks:
                        waits.setdefault(t, {}).setdefault(u, name)
        for t in sorted(waits, key=str):
            seen, todo = {}, [(t, ())]
            while todo:
                at, way = todo.pop()
                for u, by in waits.get(at, {}).items():
                    if u == t:
                        self.err(self.fns[by].line,
                                 f"{' and '.join(sorted({*way, by}))} could "
                                 f"wait in a circle: whoever has a {t} could "
                                 f"be waiting for a {t}")
                        todo = []
                        break
                    if u not in seen:
                        seen[u] = True
                        todo.append((u, (*way, by)))

    def check_task(self, n):
        """That it makes no odds which runs first. So a task is a call, whose
           signature says all that it can do: read what it is given."""
        call = n.call
        fn = self.fns.get(call.fn.id) if isinstance(call, Call) \
            and isinstance(call.fn, Name) else None
        if fn is None:
            return self.err(n.line, "a line of a `together` is a call of a "
                            "function, `name = f(x)`, and nothing else")
        why = None
        params, ret = self.tc.fn_sig[fn.name]
        if any(p.ty.name.startswith("&mut") for p in fn.params):
            why = "writes what it is lent, which another task may be reading"
        elif set(fn.uses) - {"clock.deadline"} and "held.ask" not in fn.uses:
            why = f"uses {sorted(set(fn.uses) - {'clock.deadline'})}, and " \
                  f"which task would do so first is not known"
        elif fn.fails:
            why = f"can fail with {sorted(f.name for f in fn.fails)}, and " \
                  f"there is nobody to handle that. Return what went wrong"
        elif any(self.tc.linear_reachable(t) for t in (*params, ret)):
            why = "takes or gives something that has to be discharged"
        if why:
            self.err(n.line, f"{fn.name} cannot be a task: it {why}")
        own = {x.name for x in walk(n.els) if isinstance(x, Let)}
        for part, what in ((call, "what a task is given"),
                           (n.els, "a task's `else`")):
            if Interp.writes(self, part) - (own if part is n.els else set()):
                self.err(n.line, f"{what} writes to a name, and the other "
                                 f"tasks may have begun. Do it before or after")
            for x in walk(part):
                if isinstance(x, Name) and x.id in set(n.names) - own:
                    self.err(n.line, f"{x.id} is another task's answer, or "
                                     f"this one's, and there is none until "
                                     f"all of them end")

    def check_handler(self, node, fn):
        arms = {a[0] for a in node.handler}
        v = node.value
        callee = self.fns.get(v.fn.id) if isinstance(v, Call) \
            and isinstance(v.fn, Name) else None
        if callee is None:
            return
        can = {f.name for f in callee.fails}
        for a in arms - can - {"_"}:
            self.err(node.line,
                     f"{fn.name} handles {a} from {callee.name}, which cannot "
                     f"raise it: its row is {sorted(can) or '{}'}."
                     f"\n        The arm is dead code")

    def check_match(self, node, owner):
        covered = {a[0] for a in node.arms}
        owners, unknown = set(), set()
        for c in covered - {"_"}:
            o = self.variant_owner.get(c)
            (owners.add(o) if o else unknown.add(c))
        if unknown:
            self.err(node.line,
                     f"match in {owner} has an arm for {sorted(unknown)}, "
                     f"which is not a variant of any type")
            return
        if len(owners) > 1:
            self.err(node.line,
                     f"match in {owner} mixes variants of "
                     f"{sorted(owners)}; a match scrutinises one type")
            return
        if not owners:
            if "_" not in covered:
                self.err(node.line, f"match in {owner} has no arms")
            return
        t = self.types[owners.pop()]
        carries = {vn: len(fs) for vn, fs in t.variants}
        for vn, binds, _ in node.arms:
            # A sum's payload is positional, so a named one binds nothing.
            if any(isinstance(b, str) for b in binds):
                self.err(node.line,
                         f"match in {owner} takes {vn} by field name, but a "
                         f"sum's payload has no names. Write {vn}(..)")
            elif len(binds) > carries.get(vn, len(binds)):
                self.err(node.line,
                         f"match in {owner} binds {len(binds)} values from "
                         f"{vn}, which carries {carries[vn]}")
        missing = {vn for vn, _ in t.variants} - covered
        if missing and "_" not in covered:
            self.err(node.line,
                     f"non-exhaustive match in {owner}: {t.name} variants "
                     f"{sorted(missing)} are not covered")

    def check_call(self, node, name, fn, declared, rows, handled):
        callee = self.fns.get(name)
        if name == "make_room" and node.args \
                and not isinstance(root(node.args[0]), Name):
            self.err(node.line,
                     f"{fn.name} makes room in a value that has no name, so "
                     f"nothing could use it. Bind it first")
        if callee is None:
            return
        missing = set(callee.uses) - declared
        if missing:
            self.err(node.line,
                     f"{fn.name} calls {name}, which uses "
                     f"{sorted(missing)}, not in its own `uses` row")
        # EVERY call, not only the ones the author marked. An unmarked
        # fallible call used to walk straight past this.
        leaked = {f.name for f in callee.fails} - rows - handled
        if leaked:
            self.err(node.line,
                     f"{fn.name} calls {name}, which can raise "
                     f"{sorted(leaked)}, and neither declares them nor "
                     f"handles them with `else`")

    def check_effect_use(self, node, opname, fn, declared):
        if opname not in self.op_of:
            return
        if opname not in declared:
            self.err(node.line,
                     f"{fn.name} performs {opname} without declaring it in `uses`")

    # ── specification position, as an allow-list ────────────────────────

    def check_regions(self):
        for r in self.regions():
            if not r.is_spec:
                continue
            self.check_spec(r, r.node)

    def bound_by(self, n):
        """Names a node introduces for its children. Without this a
           quantifier variable looks like a name out of scope."""
        if isinstance(n, Quant):
            return {n.var}
        if isinstance(n, Let):
            return {n.name}
        return set()

    def arm_scope(self, binds):
        return {b[1] if isinstance(b, tuple) else b for b in (binds or [])}

    def check_spec(self, r, n):
        """Permitted node types are enumerated; everything else is refused.
           The old version denied a list of bad nodes, so `Index` — partial,
           and the exact thing `at(xs, i)` was banned for — sailed through,
           and any node added later would have too."""
        if n is None:
            return
        ln = getattr(n, "line", r.line) or r.line
        w = r.where()

        if not isinstance(n, SPEC_ALLOWED):
            self.err(ln, SPEC_REFUSED.get(
                type(n).__name__,
                f"{w} uses `{type(n).__name__}`, which a specification may "
                f"not contain. Specification position is an allow-list: a "
                f"construct is refused until someone decides it is total "
                f"and pure").format(w=w))
            return

        # `Index` is allowed, and owes `index < len(xs)` as a proof
        # obligation. Refusing it outright was the wrong rule: it left an
        # author no way to state the ordering property of any
        # array-backed structure, so they stated a weaker one instead.
        # Partiality is an obligation here, exactly as it is for `the`.
        if isinstance(n, Bin) and n.op in ("/", "%") \
                and not (isinstance(n.r, Lit) and n.r.value != 0):
            self.err(ln, f"{w} uses `{n.op}` with a divisor that is not a "
                         f"non-zero literal: {show(n.r)}.\n"
                         f"        A specification must be defined on every "
                         f"input, and there is nothing here to raise to")
        if isinstance(n, Match):
            # Per arm. Unioning every arm's binders and handing the union
            # to all of them let `Err(b) => a` name the other arm's `a`.
            self.check_match(n, w)
            self.check_spec(r, n.scrut)
            for _, binds, body in n.arms:
                self.check_spec(Region(r.kind, r.owner, r.node,
                                       r.scope | self.arm_scope(binds),
                                       r.line), body)
            return
        if isinstance(n, Name):
            self.check_spec_name(r, n, ln)
        if isinstance(n, Call):
            self.check_spec_call(r, n, ln)

        extra = self.bound_by(n)
        inner = r if not extra else Region(r.kind, r.owner, r.node,
                                           r.scope | extra, r.line)
        for c in children(n):
            # the callee of a call is diagnosed by check_spec_call; do not
            # also report it as a name out of scope
            if isinstance(n, Call) and c is n.fn:
                continue
            self.check_spec(inner, c)

    def check_spec_name(self, r, n, ln):
        if n.id in r.scope or n.id in self.variant_owner \
                or n.id in self.fns or n.id in self.types \
                or n.id in BUILTINS or n.id in self.effects:
            return        # an effect call is diagnosed by check_spec_call
        self.err(ln, f"{r.where()} names {n.id!r}, which is not in scope "
                     f"there. It may see {sorted(r.scope)} and nothing else.\n"
                     f"        A specification that reads the body's locals "
                     f"is not checkable by a caller")

    def check_spec_call(self, r, n, ln):
        w = r.where()
        if isinstance(n.fn, FieldGet) and isinstance(n.fn.obj, Name):
            opname = f"{n.fn.obj.id}.{n.fn.name}"
            if n.fn.obj.id in self.effects:
                self.err(ln, f"{w} performs the effect {opname}.\n"
                             f"        A specification runs with an empty "
                             f"effect row; it is checked, not done")
            else:
                self.err(ln, f"{w} calls {opname}, which is not a fact")
            return
        if not isinstance(n.fn, Name):
            self.err(ln, f"{w} calls something that is not a named fact")
            return
        name = n.fn.id
        callee = self.fns.get(name)
        if callee is not None:
            if not callee.is_fact:
                self.err(ln, f"{w} calls `fn {name}`.\n"
                             f"        A specification may call a `fact`, "
                             f"never a `fn`: a fn may have effects, may fail "
                             f"and need not terminate.\n"
                             f"        If {name} is pure and total, declare "
                             f"it `fact {name}`")
            elif len(n.args) != len(callee.params):
                self.err(ln, f"{w} calls {name} with {len(n.args)} arguments; "
                             f"it takes {len(callee.params)}")
            return
        if name in self.types or name in self.variant_owner or name == "__list":
            return
        if name == "old":
            owner = self.fns.get(getattr(r, "owner", None))
            if getattr(r, "kind", None) not in OLD_OK:
                self.err(ln, f"{w} uses `old`, which names the value an "
                             f"expression had on entry. Only an `ensures` "
                             f"has an entry to refer to")
            elif owner is not None and owner.is_fact:
                # A fact is pure and total: nothing it sees can differ
                # between entry and exit, so `old` would be the identity
                # dressed up as a claim. It is also the one `ensures`
                # that runs at run time, and there is no entry state
                # kept to evaluate it against.
                self.err(ln, f"{w} uses `old` in a fact. A fact is pure, "
                             f"so entry and exit are the same state")
            return
        spec = SPEC_BUILTINS.get(name)
        if spec is None:
            self.err(ln, f"{w} calls {name}, which is neither a fact nor one "
                         f"of the total builtins {sorted(SPEC_BUILTINS)}")
        elif len(n.args) != spec:
            # arity is what makes min/max total: `min(a, b)` always has an
            # answer, `min(xs)` does not when xs is empty.
            self.err(ln, f"{w} calls {name} with {len(n.args)} arguments; in "
                         f"a specification it takes exactly {spec}, which is "
                         f"the form that is total")

    # ── cycles and interruptibility, both off the one graph ─────────────

    def check_cycles(self):
        comp = self.sccs()
        seen = set()
        for name in sorted(comp):
            group = comp[name]
            if group in seen:
                continue
            spec_members = sorted(m for m in group
                                  if m.startswith("type ") or m in self.facts)
            if len(group) > 1 or name in self.graph().get(name, ()):
                if spec_members:
                    seen.add(group)
                    self.err(self.line_of(spec_members[0]),
                             f"a specification is part of a cycle: "
                             f"{' -> '.join(sorted(group))} -> "
                             f"{sorted(group)[0]}.\n"
                             f"        A specification has no measure and no "
                             f"safepoint, so it must terminate structurally. "
                             f"Constructing a value runs its `where`, and a "
                             f"fact's `ensures` runs on every call — both are "
                             f"edges in this cycle")
            seen.add(group)

    def line_of(self, node_name):
        if node_name.startswith("type "):
            return self.types[node_name[5:]].line
        return self.fns[node_name].line

    def check_interruptibility(self):
        reach = self.reaches_backedge()
        for name, fn in sorted(self.fns.items()):
            if fn.body is None:
                continue
            if fn.is_fact:
                continue
            for w in each(fn.body, While):
                if w.decreases is None:
                    self.err(w.line,
                             f"a `while` in {name} declares no `decreases`.\n"
                             f"        A loop and a recursive call are the "
                             f"same back-edge and owe the same measure. A "
                             f"convergence loop bounds its iterations;\n"
                             f"        that bound is the measure")
            rec = self.recursive(name)
            if rec and fn.decreases is None:
                group = self.sccs().get(name, frozenset([name]))
                via = "" if len(group) == 1 else \
                    f" (mutually, with {', '.join(sorted(group - {name}))})"
                self.err(fn.line,
                         f"{name} is recursive{via} but declares no "
                         f"`decreases`.\n"
                         f"        A recursive call is a back-edge exactly as "
                         f"a loop is, and the same obligation applies: name a "
                         f"measure that strictly falls at every call")
            if not rec and fn.decreases is not None:
                self.err(fn.line,
                         f"{name} declares `decreases` but has no back-edge "
                         f"for the measure to guard")
            for ty in sorted(self.linear_types_owned_by(fn)):
                d = self.types[ty].discharge
                if d not in self.fns or d == name:
                    continue
                missing = set(self.fns[d].uses) - set(fn.uses)
                if missing:
                    self.err(fn.line,
                             f"{name} owns a {ty}, whose discharge "
                             f"{d} uses {sorted(missing)}.\n"
                             f"        The runtime invokes that discharge in "
                             f"this frame when it unwinds, so those effects "
                             f"can happen here and belong in this row")
            if reach.get(name) and "clock.deadline" not in fn.uses:
                self.err(fn.line,
                         f"{name} can reach a back-edge — a loop, a recursive "
                         f"call, a `within`, or a quantifier in something it\n"
                         f"        evaluates — but does not declare "
                         f"`uses {{ clock.deadline }}`. What can interrupt a "
                         f"function belongs in its row.\n"
                         f"        A quantifier is a loop: that is why it is "
                         f"a safepoint, and why an empty row cannot survive one")
        # A discharge MAY reach a back-edge. It used not to be allowed to,
        # because it ran under an expired deadline and re-entered itself;
        # the grace budget and the once-only guard fixed the cause, so the
        # rule that forbade the symptom is gone.


# Why each refused construct is refused. The allow-list decides; these
# only make the refusal legible.
SPEC_REFUSED = {
    "Assign": "{w} assigns. A specification is read-only",
    "While":  "{w} contains a `while` loop, which need not terminate.\n"
              "        Quantify over a collection instead; that is finite "
              "by construction",
    "Raise":  "{w} raises. A specification is total",
    "Try":    "{w} uses `?`. A specification cannot fail",
    "Task":   "{w} runs tasks. A specification is checked, not run",
    "Serve":  "{w} serves. A specification is checked, not run",
    "Hold":   "{w} begins a standing task. A specification is checked, not run",
    "Within": "{w} opens a `within` budget. A specification is timeless: "
              "it is checked, not run",
}

# Permitted in specification position. An allow-list: a node type added to
# the grammar is refused here until someone decides it is total and pure.
SPEC_ALLOWED = (Lit, Name, Bin, Un, Call, FieldGet, Index, RecordLit, Quant,
                Match, If, Block, Let, Return, Range)

# name -> the arity that is total. `min(a, b)` always has an answer;
# `min(xs)` does not when xs is empty, which is why the arity is the rule
# and not a comment.
SPEC_BUILTINS = {
    "len": 1, "abs": 1, "popcount": 1, "empty": 1,
    "min": 2, "max": 2, "shl": 2, "shr": 2, "append": 2, "pair": 2,
    "triple": 3, "scatter": 3,
    **{name: len(takes) for name, (takes, _) in MAP_OPS.items()},
    # `old(e)` is e's value on entry. Total, because entry has already
    # happened. Legal only in an `ensures` — see the check below; there
    # is no entry state for a precondition, an invariant or a type's
    # `where` to refer to.
    "old": 1,
}

# Where an entry state exists for `old` to name.
#
# A loop invariant has one too: the enclosing function's entry. It needs
# it, because a function whose postcondition says what it did NOT change
# has no other way to carry that through its own loops. Unlike a `fn`'s
# `ensures`, an invariant is evaluated at RUN TIME, so the entry
# snapshot has to be live for the whole body and not just the
# postcondition — see `_body`.
OLD_OK = ("ensures", "invariant")


# There are no implied variants. An earlier draft unioned `Expired` into
# the row of anything using `clock.deadline`, so a written `fails { }` was
# not the row. Deleted: interruption left the error system entirely
# (`Interrupted`), and `mem.alloc`'s `Exhausted` is written, because
# running out of memory IS a decision the author handles — principle 1.


NON_EXPR = (Field, TypeRef, FailVariant, FnDecl, TypeDecl, EffectDecl,
            UseDecl)


def is_ast(x):
    """Derived, not whitelisted: anything carrying a source line that is
       not a declaration is code."""
    return hasattr(x, "line") and not isinstance(x, NON_EXPR)


def walk(node):
    if node is None:
        return
    yield node
    for c in children(node):
        yield from walk(c)


def root(place):
    """What a place is part of: `x` for `x.f[i].g`."""
    while isinstance(place, (FieldGet, Index)):
        place = place.obj
    return place


def each(node, kind):
    return (n for n in walk(node) if isinstance(n, kind))


def let_names(node):
    return {n.name for n in each(node, Let)}


def linear_within(v, path, types, seen=None):
    """Every linear record reachable from a value. Ownership follows the
       value: a `Socket` inside a `Conn` is owned by whoever holds the
       Conn, and used not to be owned by anyone."""
    seen = seen if seen is not None else set()
    if not isinstance(v, (Record, Variant, list, tuple)) or id(v) in seen:
        return
    seen.add(id(v))
    if not isinstance(v, Record):
        inside = v.payload.items() if isinstance(v, Variant) else enumerate(v)
        for k, x in inside:
            yield from linear_within(x, f"{path}.{k}", types, seen)
        return
    t = types.get(v.ty)
    if t is not None and t.linear:
        yield path, v
    for fname, fv in v.fields.items():
        yield from linear_within(fv, f"{path}.{fname}", types, seen)


def contains(outer, target):
    """Is `target` reachable from `outer`? A value handed onward by being
       returned has left the frame, however deeply it is wrapped."""
    if outer is target:
        return True
    if isinstance(outer, Record):
        return any(contains(f, target) for f in outer.fields.values())
    if isinstance(outer, Variant):
        return any(contains(f, target) for f in outer.payload.values())
    if isinstance(outer, (list, tuple)):
        return any(contains(x, target) for x in outer)
    return False


def has_within(node) -> bool:
    if isinstance(node, Within):
        return True
    return any(has_within(c) for c in children(node))


def has_loop(node) -> bool:
    if isinstance(node, While):
        return True
    return any(has_loop(c) for c in children(node))


def mentions_result(n) -> bool:
    if isinstance(n, Name):
        return n.id == "result"
    return any(mentions_result(c) for c in children(n))


def eq(a, b) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, Name):
        return a.id == b.id
    if isinstance(a, Lit):
        return a.value == b.value
    if isinstance(a, Bin):
        return a.op == b.op and eq(a.l, b.l) and eq(a.r, b.r)
    if isinstance(a, Un):
        return a.op == b.op and eq(a.e, b.e)
    if isinstance(a, Call):
        return eq(a.fn, b.fn) and len(a.args) == len(b.args) \
            and all(eq(x, y) for x, y in zip(a.args, b.args))
    if isinstance(a, FieldGet):
        return a.name == b.name and eq(a.obj, b.obj)
    return False



def children(node):
    for k, v in vars(node).items():
        if k == "line":
            continue
        if is_ast(v):
            yield v
        elif isinstance(v, list):
            for x in v:
                if isinstance(x, tuple):
                    for y in x:
                        if is_ast(y):
                            yield y
                elif is_ast(x):
                    yield x
                elif isinstance(x, FailVariant) and x.when is not None:
                    yield x.when


# ─────────────────────────────────────────────────────────── evaluator

class Interp:
    in_spec = 0
    deadline = None          # host sets this; None disables preemption
    safepoints = 0
    spec_rejections = 0
    discharged = None
    measures = None          # (scc, value, fn) per in-flight recursive frame
    frames = None            # owned linear values, innermost last
    depth = 0
    edepth = 0
    max_edepth = 0
    discharge_failures = None
    host = None              # implementations of body-less fns
    discharging = None       # values mid-discharge; no re-entry
    in_grace = False
    grace_ms = 100           # the unwind's own budget
    max_depth = 0            # set from the host's own limit at init
    within_elapsed = 0       # how many scoped budgets ran out

    # Memory does not run out here. Without this every task that has an `else`
    # does, for whoever wants to see what happens then.
    room = True
    ask_ms = 10000           # how long one call may have what is held

    # Who connects, as the bytes that each sends: this has no network. What is
    # said to them is in `said`. `did` is whether this one has yet had any
    # effect that somebody else could see.
    visits = None
    said = None
    heard = b""
    did = False
    visit_ms = 10000

    @staticmethod
    def now():
        import time as _t
        return _t.monotonic()

    def __init__(self, decls, file="<hew>", trace=False):
        self.file = file
        self.types = {d.name: d for d in decls if isinstance(d, TypeDecl)}
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        self.effects = {d.name: d for d in decls if isinstance(d, EffectDecl)}
        self.handlers = {}
        self.trace = trace
        self.discharged = []
        self.discharge_failures = []
        self.discharging = set()
        self.host = {}
        self.measures = []
        self.frames = []
        self.standing = []       # what each of them holds
        # Derived from the host's limit, not a guess: a hew call
        # costs about a dozen interpreter frames, so bound at a
        # fifteenth of it and the runtime always declines before
        # CPython raises RecursionError.
        import sys as _s
        self.max_depth = max(16, _s.getrecursionlimit() // 15)
        self.max_edepth = max(32, _s.getrecursionlimit() // 10)
        self.group_of = Checker(decls, file).sccs()
        self.checks = {"refinement": 0, "requires": 0, "ensures": 0, "when": 0}
        self.old_entry = None       # entry snapshot, while in a postcondition
        self._written = {}
        self._writes = {}
        self.variant_owner = {}
        for t in self.types.values():
            for vn, _ in t.variants:
                self.variant_owner[vn] = t.name

    def install(self, opname, fn):
        self.handlers[opname] = fn

    def provide(self, name, fn):
        """Install the implementation of a body-less `fn` — the trusted
           surface. Separate from BUILTINS on purpose: a builtin is part
           of the language, a host function is declared in the source and
           verified by nobody."""
        self.host[name] = fn

    # ── refinements
    def check_refinement(self, tyname, value, line):
        t = self.types.get(tyname)
        if t is None or not t.where:
            return value
        # A refined integer is a claim about width too: the prover owes
        # that the value fits, so this must notice when it does not.
        base = underlying(Named(tyname), self.types)
        if isinstance(value, int) and not isinstance(value, bool) \
                and isinstance(base, Prim) and base.name in INTS:
            w, neg = INTS[base.name], base.name in SIGNED
            if not (-(1 << w - 1) if neg else 0) <= value \
                    < (1 << w - neg):
                raise HewError(f"{at(self.file, line)}: {value} does not fit "
                               f"{tyname}, which is a {base}")
        env = {"this": value}
        if isinstance(value, Record):
            env.update(value.fields)
        elif isinstance(value, Variant):
            env.update(value.payload)
        for pred in t.where:
            self.checks["refinement"] += 1
            if not truthy(self.spec(lambda: self.eval(pred, env))):
                raise HewError(
                    f"{at(self.file, line)}: refinement violated constructing "
                    f"{tyname}: {show(pred)}  [value {value!r}]")
        return value

    def discharge_live(self, owned, why, fn):
        """Something is leaving this frame sideways. Release what it owns.

        Under a GRACE BUDGET of its own. A discharge used to inherit the
        deadline that had just expired, so it could not loop, could not do
        I/O, and could not be interrupted without re-entering itself —
        49,994 frames deep, in review 3. Two static rules existed to
        forbid all of that. They were treating the symptom: the cause was
        an expired budget, so the unwind gets a fresh, bounded one.

        This is what makes a checkpoint writable. A long run holds a
        linear `Run`; the deadline fires; its discharge gets `grace_ms` to
        persist and exit cleanly. That is the batch case, and it is the
        difference between a wall-clock SIGKILL and a resumable job.

        Not `defer`: the discharge is named on the type, so it cannot be
        forgotten at a call site that does not exist yet. `why` is a raised
        variant or `Interrupted` — an interruption leaks a socket exactly
        as readily as a deadline does, and it is reached by a different
        path, so it has to be named here too."""
        outer, was = self.deadline, self.in_grace
        if not was:
            self.deadline = self.now() + self.grace_ms / 1000.0
            self.in_grace = True          # nested unwinds share one budget
        try:
            self._discharge_all(owned, why, fn)
        finally:
            self.deadline, self.in_grace = outer, was

    def _discharge_all(self, owned, why, fn):
        # The newest first, as it may stand on an older one. What one holds
        # comes after it, and is its own discharge's to deal with.
        kin = []
        for name, v in owned:
            if kin and contains(kin[-1][0][1], v):
                kin[-1].append((name, v))
            else:
                kin.append([(name, v)])
        for name, v in [x for k in reversed(kin) for x in k]:
            if v.moved or id(v) in self.discharging:
                continue              # consumed already, or mid-discharge
            t = self.types.get(v.ty)
            if not (t and t.linear and t.discharge):
                continue
            self.discharging.add(id(v))   # exactly once, however it unwinds
            self.discharged.append((v.ty, name, why))
            try:
                self.call(t.discharge, [v], fn.line)   # consumes it itself
            except (Raised, Interrupted, HewError) as e:
                # A discharge may now fail — writing a checkpoint can fail —
                # and the failure is RECORDED, not propagated: the frame is
                # already unwinding and there is nothing to propagate to.
                # The value is consumed either way; the attempt was made.
                v.moved = True
                self.discharge_failures.append(
                    (v.ty, name, getattr(e, "variant", type(e).__name__)))

    def is_linear(self, tyname):
        """Only linear types move. Plain data is copied — a Lit is not a socket."""
        t = self.types.get(tyname)
        return bool(t and t.linear)

    def spec(self, fnc):
        """Run a specification predicate without consuming anything."""
        self.in_spec += 1
        try:
            return fnc()
        finally:
            self.in_spec -= 1

    # ── calls
    def call(self, name, args, line=0):
        """Depth and frame bookkeeping, then the call itself.

        The host stack is a resource, and exhausting it killed the process
        — principle 1 inverted on the path that exists to honour it. The
        runtime bounds its own depth and declines instead. Every exit goes
        through the `finally`, so a frame cannot be left on the stack by an
        interruption."""
        fn = self.fns.get(name)
        if fn is None:
            raise HewError(f"{at(self.file, line)}: no such function {name!r}")
        if len(args) != len(fn.params):
            raise HewError(f"{at(self.file, line)}: {name} expects "
                           f"{len(fn.params)} args, got {len(args)}")
        if self.depth >= self.max_depth:
            raise Interrupted(f"{at(self.file, fn.line)}: call depth "
                              f"{self.max_depth} reached at {name}", "depth")
        self.depth += 1
        try:
            return self._invoke(fn, name, args, line)
        finally:
            self.depth -= 1

    def _invoke(self, fn, name, args, line=0):
        if fn.is_fact:
            # A fact observes; it never owns. Running it in specification
            # mode is what stops a linear value from being consumed by the
            # act of stating a property about it.
            env = {p.name: a for p, a in zip(fn.params, args)}
            result = self.spec(lambda: self.eval(fn.body, env))
            env["result"] = result
            for e in fn.ensures:
                self.checks["ensures"] += 1
                if not truthy(self.spec(lambda: self.eval(e, env))):
                    raise HewError(f"{at(self.file, fn.line)}: fact {name} does "
                                   f"not satisfy its own `ensures`: {show(e)}")
            return result

        if any(isinstance(a, Held) and p.ty.name.startswith("&")
               for p, a in zip(fn.params, args)):
            return self.ask(fn, name, args, line)
        env = {}
        owned = []
        self.frames.append(owned)
        self.standing.append([])
        try:
            result = self._body(fn, name, args, env, owned, line)
        finally:
            self.frames.pop()
            self.standing.pop()
        # What a call hands back is the caller's to account for, as what it
        # made itself is.
        if self.in_spec == 0 and self.frames:
            self.frames[-1] += [(path, v) for path, v in linear_within(
                result, f"{name}()", self.types) if not v.moved]
        return result

    def hold(self, n, env):
        """Begin a standing task. What it keeps is the frame's to discharge."""
        args = [self.eval(a, env) for a in n.call.args]
        name = n.call.fn.id
        v = self.call(name, [own(a, self.types) for a in args], n.line)
        h = Held(v, name, args, self.frames[-1])
        self.standing[-1].append(h)
        return h

    def serve(self, n, env):
        """One after another, each with a time of its own."""
        if self.visits is None:
            raise HewError(f"{at(self.file, n.line)}: only a compiled program "
                           f"can serve")
        self.eval(n.port, env)
        self.said, outer = [], self.deadline
        for k, sent in enumerate(self.visits, 1):
            self.said.append(b"")
            for part, ms in ((n.body, self.visit_ms), (n.els, 100)):
                self.heard, self.did = sent, False
                self.deadline = self.now() + ms / 1000
                try:
                    self.eval(part, {**env, "it": Record(
                        socket(self.types), {"id": k})})
                    break
                except Interrupted:
                    if self.did:
                        break
                finally:
                    self.deadline = outer

    def receive(self, _, into, most):
        got, self.heard = self.heard[:most], self.heard[most:]
        into.extend(Record(next(t for t in self.types if t.split("$")[-1]
                                == "Byte"), {"b": b}) for b in got)
        return len(got)

    def send(self, _, xs, lo, hi):
        self.did = True
        self.said[-1] += bytes(x.fields["b"] for x in xs[lo:hi])
        return True

    def ask(self, fn, name, args, line):
        """A call, lent what is held. It has a time of its own, as whoever
           asks must not leave it half done for the next. One that takes too
           long has it begun again, and whoever asked is told no more."""
        i = next(i for i, (p, a) in enumerate(zip(fn.params, args))
                 if isinstance(a, Held) and p.ty.name.startswith("&"))
        h, lent = args[i], list(args)
        # Who only looked has done nothing that anyone could see.
        self.did |= fn.params[i].ty.name.startswith("&mut") \
            or bool(set(fn.uses) - {"clock.deadline"})
        lent[i] = h.value
        outer, self.deadline = self.deadline, self.now() + self.ask_ms / 1000
        try:
            result = self._invoke(fn, name, lent, line)
            h.value = lent[i]
            return result
        except Interrupted:
            self.discharge_live([(name, h.value)], "Interrupted", fn)
            self.deadline = None
            h.value = self.call(h.by, [own(a, self.types) for a in h.args],
                                line)
            for x in linear_within(h.value, h.by, self.types):
                h.owned.append(x)
            raise HewError(f"{at(self.file, line)}: {name} had what is held "
                           f"for too long, and it was begun again") from None
        finally:
            self.deadline = outer

    def _body(self, fn, name, args, env, owned, line=0):
        # Only snapshot when the contract actually names the entry
        # state — copying a record on every call otherwise would be a
        # cost paid by programs that never ask for it.
        entry = None
        if any(uses_old(e) for e in fn.ensures) \
                or any(uses_old(i) for w in walk(fn.body)
                       if isinstance(w, While) for i in w.invariants):
            entry = {p.name: snapshot(a) for p, a in zip(fn.params, args)}
        prev_entry = self.old_entry
        self.old_entry = entry
        try:
            return self._body_inner(fn, name, args, env, owned, line, entry)
        finally:
            self.old_entry = prev_entry

    def _body_inner(self, fn, name, args, env, owned, line, entry):
        written = self.written(fn)
        for p, a in zip(fn.params, args):
            borrowed = p.ty.name.startswith("&")
            if isinstance(a, Record) and a.moved:
                raise HewError(f"{at(self.file, line)}: use of moved value "
                               f"({a.ty}) passed to {name}")
            if not borrowed and not fn.is_fact and self.in_spec == 0:
                # Every linear value REACHABLE from the argument, not just
                # the argument. A socket inside a Conn is still a socket.
                for path, v in linear_within(a, p.name, self.types):
                    v.moved = False
                    owned.append((path, v))
            env[p.name] = own(a, self.types) \
                if not borrowed and p.name in written else a

        if fn.body is None:
            h = self.host.get(name)
            if h is None:
                raise HewError(f"{at(self.file, fn.line)}: {name} is declared "
                               f"without a body and no host implementation "
                               f"is installed")
            result = h(*args)
            for _, v in owned:            # the host has it now
                v.moved = v.moved or not contains(result, v)
            return result

        frame = None
        try:
            # SAFEPOINT. Same trick as the loop: the measure has to be evaluated
            # at every back-edge because termination demands it, so scheduling
            # gets the point for free. A recursive call is a back-edge, so
            # recursion is now preemptible without touching the scheduler.
            if fn.decreases is not None:
                self.safepoints += 1
                if self.deadline is not None and self.now() > self.deadline:
                    raise Interrupted(f"{at(self.file, fn.line)}: the deadline "
                                      f"passed at the recursive call to {name}")
                group = self.group_of.get(name, frozenset([name]))
                cur = self.spec(lambda: self.eval(fn.decreases, env))
                self.checks["decreases"] = self.checks.get("decreases", 0) + 1
                if cur < 0:
                    raise HewError(f"{at(self.file, fn.line)}: `decreases` on {name} "
                                   f"is negative: {show(fn.decreases)} = {cur}")
                for i in range(len(self.measures) - 1, -1, -1):
                    g, prev, who = self.measures[i]
                    if g is not group:
                        continue
                    if cur >= prev:
                        raise HewError(
                            f"{at(self.file, fn.line)}: `decreases` did not fall on "
                            f"the recursive call {who} -> {name}: "
                            f"{show(fn.decreases)} went {prev} -> {cur}")
                    break
                frame = (group, cur, name)
                self.measures.append(frame)


            # Inside the try, all of it: a precondition can be interrupted
            # (a quantifier in a `requires` reaches the safepoint) and so
            # can the measure, and this frame already owns its linear
            # arguments by here. The measure block used to sit outside.
            for r in fn.requires:
                self.checks["requires"] += 1
                if not truthy(self.spec(lambda: self.eval(r, env))):
                    raise HewError(f"{at(self.file, fn.line)}: precondition "
                                   f"failed in {name}: {show(r)}")
            try:
                result = self.eval(fn.body, env)
            finally:
                # `&mut` lends the PLACE. A field write reaches the caller
                # because records are shared; `p = e` rebinds the name, so
                # what it now holds is handed back, on every exit (law 2).
                for i, p in enumerate(fn.params):
                    if p.ty.name.startswith("&mut"):
                        args[i] = env[p.name]
        except Interrupted:
            self.discharge_live(owned, "Interrupted", fn)
            raise
        except HewError:
            # A broken contract unwinds the frame exactly as an
            # interruption does, and leaks exactly as readily.
            self.discharge_live(owned, "HewError", fn)
            raise
        except Raised as r:
            self.discharge_live(owned, r.variant, fn)
            fv = next((f for f in fn.fails if f.name == r.variant), None)
            if fv is None:
                raise HewError(f"{at(self.file, fn.line)}: {name} raised "
                               f"{r.variant}, not in its `fails` row")
            if fv.when is not None:
                self.checks["when"] += 1
                e2 = {p.name: v for p, v in zip(fn.params, args)}
                e2.update(r.payload)
                if not truthy(self.spec(lambda: self.eval(fv.when, e2))):
                    raise HewError(
                        f"{at(self.file, fv.line)}: {name} raised {r.variant} but "
                        f"its `when` does not hold: {show(fv.when)}")
            raise
        finally:
            if frame is not None:
                self.measures.pop()

        if self.in_spec == 0:
            for h in reversed(self.standing[-1]):
                self.discharge_live(list(linear_within(
                    h.value, h.by, self.types)), "ended", fn)
        for pname, v in owned:
            if v.moved:
                continue
            if v is result or contains(result, v):
                # Handed onward by being returned. This is the `open`
                # shape the ownership rule exists for, and without the
                # exemption no acquiring function could be written.
                continue
            t = self.types.get(v.ty)
            # The discharge function is the terminal consumer; it does not
            # itself have to hand the value on to anyone.
            if t and t.discharge == name:
                v.moved = True
                continue
            raise HewError(
                f"{at(self.file, fn.line)}: {name} does not consume the linear "
                f"{v.ty} it was given as {pname!r}; a linear value must be "
                f"passed on or discharged")
        pass  # `result.moved = False` deleted: it laundered a consumed
              # value back to unconsumed, so `close(s); s` double-freed.
        for p, a in zip(fn.params, args):
            if p.ty.name.startswith("&") and isinstance(a, Record):
                a.moved = False
        post = {p.name: v for p, v in zip(fn.params, args)}
        post["result"] = result
        for e in fn.ensures:
            self.checks["ensures"] += 1
            if not truthy(self.spec(lambda: self.eval_post(e, post, entry))):
                raise HewError(f"{at(self.file, fn.line)}: postcondition failed in "
                               f"{name}: {show(e)}")
        return result

    def written(self, fn):
        """The parameters this function may write, by assignment or by
           lending. Only those need a copy of their own."""
        if fn.name not in self._written:
            self._written[fn.name] = self.writes(fn.body)
        return self._written[fn.name]

    def writes(self, node):
        """The names a piece of code may write, by assignment or by lending."""
        out = set()
        for n in walk(node):
            places = [n.target] if isinstance(n, Assign) else []
            if isinstance(n, Call) and isinstance(n.fn, Name) \
                    and n.fn.id in self.fns:
                places = [a for p, a in zip(self.fns[n.fn.id].params, n.args)
                          if p.ty.name.startswith("&mut")]
            elif isinstance(n, Call) and isinstance(n.fn, Name) \
                    and n.fn.id == "make_room":
                # Not to its value, but to where it is kept.
                places = n.args[:1]
            for t in places:
                t = root(t)
                if isinstance(t, Name):
                    out.add(t.id)
        return out

    def eval_post(self, e, post, entry):
        """A postcondition, where `old(x)` names what was handed in."""
        prev = self.old_entry
        self.old_entry = entry
        try:
            return self.eval(e, post)
        finally:
            self.old_entry = prev

    # ── expressions
    def eval(self, n, env):
        # The interpreter's own stack is the resource, and a hew call
        # costs a variable number of frames — ten parens per call was
        # enough to reach CPython's limit under a call-depth cap. Count
        # what actually runs out.
        self.edepth += 1
        try:
            if self.edepth >= self.max_edepth:
                raise Interrupted(f"{at(self.file, getattr(n, 'line', 0))}: "
                                  f"evaluation depth {self.max_edepth} "
                                  f"reached", "depth")
            return self._eval(n, env)
        finally:
            self.edepth -= 1

    def _eval(self, n, env):
        if isinstance(n, Lit):
            return n.value
        if isinstance(n, Name):
            if n.id in env:
                return env[n.id]
            if n.id in self.variant_owner:
                return Variant(n.id, {})
            raise HewError(f"{at(self.file, n.line)}: unbound name {n.id!r}")
        if isinstance(n, Block):
            v = None
            with scope(env, {}) as bind:
                for s in n.stmts:
                    v = self.exec_stmt(s, env, bind)
            return v
        if isinstance(n, Un):
            v = self.eval(n.e, env)
            if isinstance(v, float):
                return hewfloat.negate(v)
            return (not truthy(v)) if n.op == "!" else -v
        if isinstance(n, Bin):
            return self.binop(n, env)
        if isinstance(n, If):
            if truthy(self.eval(n.cond, env)):
                return self.eval(n.then, env)
            return self.eval(n.els, env) if n.els is not None else None
        if isinstance(n, FieldGet):
            o = self.eval(n.obj, env)
            if isinstance(o, Record):
                return o.fields[n.name]
            if isinstance(o, Variant):
                return o.payload[n.name]
            if isinstance(o, dict):
                return o[n.name]
            raise HewError(f"{at(self.file, n.line)}: no field {n.name!r} on {o!r}")
        if isinstance(n, Index):
            o, k = self.operands([n.obj, n.key], env)
            if isinstance(o, dict):
                return o.get(k, set())
            if isinstance(o, Table):
                if not o.has(k):
                    raise HewError(f"{at(self.file, n.line)}: {k} is not a key "
                                   f"of `{show(n.obj)}`")
                return o[k]
            if not 0 <= k < len(o):
                raise HewError(f"{at(self.file, n.line)}: index {k} of a list "
                               f"of {len(o)}")
            return o[k]
        if isinstance(n, RecordLit):
            fields = {k: own(self.eval(v, env), self.types)
                      for k, v in n.fields}
            # Worked out as written, and held as declared, which shows.
            fields = {f.name: fields[f.name] for f in self.types[n.ty].fields}
            rec = Record(n.ty, fields)
            self.check_refinement(n.ty, rec, n.line)
            # Ownership follows the value. A linear value a function CREATES
            # is owned by that frame exactly as one it was handed: `owned`
            # used to be built from parameters only, so every acquiring
            # function -- the actual shape of resource code -- leaked.
            if self.in_spec == 0 and self.frames:
                for path, v in linear_within(rec, "<created>", self.types):
                    self.frames[-1].append((path, v))
            return rec
        if isinstance(n, Quant):
            return self.quant(n, env)
        if isinstance(n, Call):
            return self.do_call(n, env)
        if isinstance(n, Try):
            return self.eval(n.inner, env)
        if isinstance(n, Raise):
            payload = {k: self.eval(v, env) for k, v in n.payload}
            raise Raised(n.variant, payload)
        if isinstance(n, Match):
            return self.do_match(n, env)
        if isinstance(n, Return):
            return self.eval(n.e, env)
        if isinstance(n, Assign):
            return self.do_assign(n, env)
        if isinstance(n, While):
            return self.do_while(n, env)
        if isinstance(n, Within):
            return self.do_within(n, env)
        if isinstance(n, Hold):
            return self.hold(n, env)
        if isinstance(n, Serve):
            return self.serve(n, env)
        if isinstance(n, Task):
            # One after another.
            return self.eval(n.call if self.room or n.els is None else n.els,
                             env)
        raise HewError(f"unhandled node {type(n).__name__}")

    def do_while(self, n, env):
        """Invariants hold on entry and after every iteration; the `decreases`
           measure strictly falls and stays non-negative."""
        def check_invs(when):
            for inv in n.invariants:
                self.checks["invariant"] = self.checks.get("invariant", 0) + 1
                if not truthy(self.spec(lambda: self.eval(inv, env))):
                    raise HewError(f"{at(self.file, n.line)}: loop invariant "
                                   f"{when}: {show(inv)}")

        def safepoint():
            # Every back-edge passes here: there is no loop without a
            # measure, hence no un-preemptable loop. No signals required.
            self.safepoints += 1
            if self.deadline is not None and self.now() > self.deadline:
                raise Interrupted(f"{at(self.file, n.line)}: the deadline "
                                  f"passed at a loop back-edge")

        def measure():
            if n.decreases is None:
                return None
            self.checks["decreases"] = self.checks.get("decreases", 0) + 1
            return self.spec(lambda: self.eval(n.decreases, env))

        # The measure belongs to the back-edge. It is evaluated when a pass
        # is about to start, where the invariant and the guard both hold,
        # so it need not be defined — or fall — for a pass that never
        # happens. Recursion has always worked this way.
        check_invs("does not hold on entry")
        prev, v = None, None
        safepoint()
        while truthy(self.eval(n.cond, env)):
            cur = measure()
            if cur is not None and cur < 0:
                raise HewError(
                    f"{at(self.file, n.line)}: `decreases` measure is "
                    f"negative: {show(n.decreases)} = {cur}")
            if prev is not None and cur >= prev:
                raise HewError(
                    f"{at(self.file, n.line)}: `decreases` did not fall between "
                    f"iterations: {show(n.decreases)} went {prev} -> {cur}")
            prev = cur
            v = self.eval(n.body, env)
            check_invs("violated after an iteration")
            safepoint()
        return v

    def do_within(self, n, env):
        """A budget of your own, and the only catchable one.

        The inherited deadline is uncatchable because a callee that can
        continue past it makes it advisory. A budget you opened is
        different: it is yours, it can only ever be tighter than what you
        inherited, and catching it cannot extend anything. So the `else`
        here fires for the inner budget and never for the outer one --
        that distinction is the whole construct.

        No `cancel` to remember. The budget is released by leaving the
        block, which is not a thing a call site can skip."""
        ms = self.eval(n.ms, env)
        inner = self.now() + ms / 1000.0
        outer = self.deadline
        if outer is not None:
            inner = min(inner, outer)      # tighter only, never looser
        self.deadline = inner
        try:
            return self.eval(n.body, env)
        except Interrupted as e:
            # Whose budget ran out? A `within` owns a span of time. It does
            # not own the inherited deadline, and it does not own the
            # interpreter's stack — catching either would report a
            # rejection to the caller as a successful fallback.
            if e.kind != "deadline":
                raise
            if outer is not None and self.now() > outer:
                raise
            self.within_elapsed += 1
            self.deadline = outer
            return self.eval(n.els, env)
        finally:
            self.deadline = outer

    def path_records(self, node, env):
        """Every record an assignment path passes through, innermost
           first. A write to one of them can falsify the `where` of any
           record that holds it."""
        out, cur, seen = [], node, 0
        while seen < 32:
            seen += 1
            if isinstance(cur, (FieldGet, Index)):
                cur = cur.obj
            else:
                break
            try:
                v = self.eval(cur, env)
            except HewError:
                break
            if isinstance(v, Record):
                out.append(v)
        return out

    def store(self, t, val, env, line):
        """Put what a callee left in a lent place back in that place."""
        if isinstance(t, Name):
            env[t.id] = val
        elif isinstance(t, FieldGet):
            self.eval(t.obj, env).fields[t.name] = val
        elif isinstance(t, Index):
            self.eval(t.obj, env)[self.eval(t.key, env)] = val
        else:
            raise HewError(f"{at(self.file, line)}: {show(t)} is not a place, "
                           f"so nothing can be written back to it")
        for rec in self.path_records(t, env):
            self.check_refinement(rec.ty, rec, line)

    def do_assign(self, n, env):
        val = own(self.eval(n.value, env), self.types)
        t = n.target
        if isinstance(t, Name):
            if t.id not in env:
                raise HewError(f"{at(self.file, n.line)}: assign to unbound {t.id!r}")
            env[t.id] = val
            return val
        if isinstance(t, FieldGet):
            obj = self.eval(t.obj, env)
            if not isinstance(obj, Record):
                raise HewError(f"{at(self.file, n.line)}: cannot assign a field of "
                               f"{obj!r}")
            if obj.moved:
                raise HewError(f"{at(self.file, n.line)}: use of moved value "
                               f"({obj.ty})")
            obj.fields[t.name] = val
            # Every record the write reaches through, not just the one
            # written. `b.cells[0].v = 999` mutates a Cell in place, and
            # checking only the Cell left the containing Box's `where`
            # unchecked — statically and at run time. Writing through a
            # list was the way in, which is precisely what deleting
            # `set_at` was meant to prevent.
            for rec in self.path_records(t, env):
                self.check_refinement(rec.ty, rec, n.line)
            return val
        if isinstance(t, Index):
            raise HewError(f"{at(self.file, n.line)}: cannot assign through "
                           f"`[]`: a list is a value. Build a new one with "
                           f"`append` and assign the field")
        raise HewError(f"{at(self.file, n.line)}: bad assignment target")

    def exec_stmt(self, s, env, bind=None):
        if isinstance(s, Let):
            bind = bind or env.__setitem__
            try:
                v = own(self.eval(s.value, env), self.types)
            except Raised as r:
                if s.handler is None:
                    raise
                for vn, binds, body in s.handler:
                    if vn == r.variant:
                        got = {}
                        for b in (binds or []):
                            key = b[0] if isinstance(b, tuple) else b
                            asname = b[1] if isinstance(b, tuple) else b
                            if key in r.payload:
                                got[asname] = r.payload[key]
                        # the arm's value is what the `let` binds: an arm is an
                        # expression, not an early exit. (mid-body `return` was
                        # deleted from the language; this is the consequence.)
                        with scope(env, got):
                            v = own(self.eval(body, env), self.types)
                        bind(s.name, v)
                        return v
                raise
            bind(s.name, v)
            return v
        return self.eval(s, env)

    def do_match(self, n, env):
        v = self.eval(n.scrut, env)
        name = v.name if isinstance(v, Variant) else str(v)
        for vn, binds, body in n.arms:
            if vn == name or vn == "_":
                got = {}
                if isinstance(v, Variant):
                    for b in binds:
                        if isinstance(b, tuple):
                            slot, asname = b
                            if slot in v.payload:
                                got[asname] = own(v.payload[slot], self.types)
                        elif b in v.payload:
                            got[b] = own(v.payload[b], self.types)
                with scope(env, got):
                    return self.eval(body, env)
        raise HewError(f"{at(self.file, n.line)}: no match arm for {name}")

    def operands(self, nodes, env, callee=None):
        """Left to right, each a value (law 11). One that something later can
           write is given a copy of its own, unless it is lent: an operand
           after it, or the callee through a `&mut`."""
        kinds = [p.ty.name for p in callee.params] if callee else []
        shared = any(k.startswith("&mut") for k in kinds)
        out = []
        for i, a in enumerate(nodes):
            v = self.eval(a, env)
            if isinstance(v, (Record, Variant, list, Table)) \
                    and not (i < len(kinds) and kinds[i].startswith("&")) \
                    and (shared or any(map(self.may_write, nodes[i + 1:]))):
                v = own(v, self.types)
            out.append(v)
        return out

    def may_write(self, node):
        # Keyed on the node, which is kept so that its id stays its own.
        if id(node) not in self._writes:
            self._writes[id(node)] = node, bool(self.writes(node))
        return self._writes[id(node)][1]

    def do_call(self, n, env):
        if isinstance(n.fn, Name):
            name = n.fn.id
            if name == "__list" and getattr(n, "makes", None) in MAPS:
                return Table(n.makes == "ordered")
            if name == "__list":
                return [own(self.eval(a, env), self.types) for a in n.args]
            if name == "old":
                # The entry state, which only a postcondition has.
                if self.old_entry is None:
                    raise HewError(f"{at(self.file, n.line)}: `old` outside a "
                                   f"postcondition")
                e2 = dict(env)
                e2.update(self.old_entry)
                return self.eval(n.args[0], e2)
            args = self.operands(n.args, env, self.fns.get(name))
            if name == "append":
                if len(args[0]) >= (1 << 32) - 1:
                    raise HewError(f"{at(self.file, n.line)}: `append` to a "
                                   f"list with no room for one more")
                args[1] = own(args[1], self.types)
            if name in MAP_OPS:
                return self.map_op(name, args, n.line)
            if name in BUILTINS:
                return BUILTINS[name](*args)
            if name in self.variant_owner:
                args = [own(a, self.types) for a in args]
                owner = self.types[self.variant_owner[name]]
                spec = next(p for vn, p in owner.variants if vn == name)
                var = Variant(name, {f.name: a for f, a in zip(spec, args)})
                # A sum type is refined too. Only records were, so a
                # `where false` on a sum admitted every value in silence.
                return self.check_refinement(owner.name, var, n.line)
            if name in self.types:
                return self.check_refinement(name, args[0], n.line)
            lent = list(args)
            try:
                return self.call(name, args, n.line)
            finally:
                for was, now, place in zip(lent, args, n.args):
                    if now is not was:
                        self.store(place, now, env, n.line)
        if isinstance(n.fn, FieldGet) and isinstance(n.fn.obj, Name):
            opname = f"{n.fn.obj.id}.{n.fn.name}"
            args = self.operands(n.args, env)
            eff = self.effects.get(n.fn.obj.id)
            if eff:
                op = next((o for o in eff.ops if o.name == n.fn.name), None)
                if op:
                    e2 = {p.name: a for p, a in zip(op.params, args)}
                    for r in op.requires:
                        self.checks["requires"] += 1
                        if not truthy(self.spec(lambda: self.eval(r, e2))):
                            raise HewError(
                                f"{at(self.file, n.line)}: effect obligation failed "
                                f"for {opname}: {show(r)}")
            h = self.handlers.get(opname)
            if h is None:
                raise HewError(f"{at(self.file, n.line)}: no handler for {opname}")
            return h(*args)
        raise HewError(f"{at(self.file, n.line)}: cannot call {n.fn!r}")

    def map_op(self, name, args, line):
        m, *rest = args
        if name == "keys":
            self.safepoints += 1
            if self.deadline is not None and self.now() > self.deadline:
                raise Interrupted(f"{at(self.file, line)}: the deadline passed "
                                  f"before `keys`")
        elif name == "keep":
            rest = [own(x, self.types) for x in rest]
        try:
            return getattr(m, name)(*rest)
        except LookupError as e:
            raise HewError(f"{at(self.file, line)}: {e.args[0]}")

    def quant(self, n, env):
        if isinstance(n.src, Range):
            lo = self.eval(n.src.lo, env)
            hi = self.eval(n.src.hi, env)
            out = True if n.kind == "all" else False
            i = lo
            while i < hi:
                # A range is a back-edge like any other, so it is
                # interruptible — the row already has to declare it.
                self.safepoints += 1
                if self.deadline is not None and self.now() > self.deadline:
                    raise Interrupted(f"{at(self.file, n.line)}: the deadline "
                                      f"passed inside a range quantifier")
                e2 = dict(env)
                e2[n.var] = i
                got = truthy(self.eval(n.pred, e2))
                if n.kind == "all" and not got:
                    return False
                if n.kind == "any" and got:
                    return True
                i += 1
            return out
        return self._quant_coll(n, env)

    def _quant_coll(self, n, env):
        if n.over_type:
            raise HewError(f"{at(self.file, n.line)}: quantification over a type "
                           f"is static-only; no finite domain at run time")
        src = self.eval(n.src, env)
        items = list(src) if not isinstance(src, dict) else list(src.keys())
        hits, witness = 0, None
        for it in items:
            # SAFEPOINT. A quantifier is finite but not cheap: nested, it is
            # quadratic, and the collection is attacker-shaped. This is the
            # second payoff of the specification split — there is now exactly
            # one kind of loop a specification can contain, so one poll
            # bounds every specification in the language.
            self.safepoints += 1
            if self.deadline is not None and self.now() > self.deadline:
                self.spec_rejections += 1
                raise Interrupted(
                    f"{at(self.file, n.line)}: gave up evaluating "
                    f"`{show(n)}` after the deadline ({len(items)} items)")
            e2 = dict(env)
            e2[n.var] = it
            if truthy(self.eval(n.pred, e2)):
                hits += 1
                if witness is None:
                    witness = it
                if n.kind == "any":
                    return True
            elif n.kind == "all":
                return False
        if n.kind == "all":
            return True
        if n.kind == "any":
            return False
        if n.kind == "one":
            return hits == 1
        if n.kind == "the":
            # `the` is the elimination form for `one`: it names the witness
            # that `one` only asserts exists. Well-definedness — that there
            # is exactly one — is the obligation a solver discharges from the
            # `one` above it. Until there is a solver, it is checked here,
            # and a failure is a hole in the proof, not a program error.
            if hits != 1:
                raise HewError(
                    f"{at(self.file, n.line)}: `{show(n)}` is not well defined: "
                    f"{hits} of {len(items)} items satisfy it, not exactly 1.\n"
                    f"        `the` is only usable where a `one` holds")
            return witness
        return hits

    def fit(self, n, v):
        """Every arithmetic result fits the width its type declares, or
           the program is wrong.

        Not an error variant: a raise would have to be in a `fails` row,
        and putting `Overflow` in every row is the implied-variant
        mistake this project already deleted. An undischarged obligation
        firing at run time is the same event as `the` turning out not to
        be well defined, and it is reported the same way."""
        if not n.width or not isinstance(v, int) or isinstance(v, bool):
            return v
        lo, hi = ((-(1 << (n.width - 1)), (1 << (n.width - 1)) - 1)
                  if n.signed else (0, (1 << n.width) - 1))
        if lo <= v <= hi:
            return v
        kind = "overflowed" if v > hi else "underflowed"
        raise HewError(
            f"{at(self.file, n.line)}: `{show(n)}` {kind} "
            f"{'i' if n.signed else 'u'}{n.width}: {v} is outside "
            f"[{lo}, {hi}].\n"
            f"        The no-overflow obligation on this operation was "
            f"not discharged. Bound the inputs so it can be")

    def binop(self, n, env):
        op = n.op
        if op == "&&":
            return truthy(self.eval(n.l, env)) and truthy(self.eval(n.r, env))
        if op == "||":
            return truthy(self.eval(n.l, env)) or truthy(self.eval(n.r, env))
        if op == "==>":
            return (not truthy(self.eval(n.l, env))) or truthy(self.eval(n.r, env))
        a, b = self.operands([n.l, n.r], env)
        if isinstance(a, float) and op in FLOAT_ARITH:
            return hewfloat.arith(op, a, b)
        if op == "in":
            if isinstance(b, dict):
                return a in b
            return a in b
        if op in ("/", "%"):
            if b == 0:
                raise HewError(f"{at(self.file, n.line)}: `{show(n)}` divides "
                               f"by zero")
            # Towards zero, as the hardware and the prover do it. Python
            # rounds down, which differs for a negative operand.
            q = abs(a) // abs(b)
            q = q if (a < 0) == (b < 0) else -q
            return self.fit(n, q if op == "/" else a - q * b)
        return self.fit(n, {
            "+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
            "==": lambda: a == b, "!=": lambda: a != b,
            "<": lambda: ranked(a) < ranked(b), ">": lambda: ranked(a) > ranked(b),
            "<=": lambda: ranked(a) <= ranked(b),
            ">=": lambda: ranked(a) >= ranked(b),
            "&": lambda: a & b, "|": lambda: a | b, "^": lambda: a ^ b,
        }[op]())


def uses_old(e):
    """Does this expression name the entry state?"""
    return any(isinstance(n, Call) and isinstance(n.fn, Name)
               and n.fn.id == "old" for n in walk(e))


def snapshot(v, depth=0):
    """What a value looked like on entry.

    `old(e)` is only meaningful because a `&mut` record is mutated in
    place; holding the same object would make `old(x) == x` true by
    construction. Records are copied, and so are the lists and sets
    that hold them. Bounded, because a cyclic value is a bug elsewhere
    and not a reason to hang."""
    if depth > 16:
        return v
    if isinstance(v, Record):
        return Record(v.ty, {k: snapshot(x, depth + 1)
                             for k, x in v.fields.items()}, v.moved)
    if isinstance(v, Variant):
        return Variant(v.name, {k: snapshot(x, depth + 1)
                                for k, x in v.payload.items()})
    if isinstance(v, list):
        return [snapshot(x, depth + 1) for x in v]
    if isinstance(v, (set, frozenset)):
        return {snapshot(x, depth + 1) for x in v}
    if isinstance(v, dict):
        return {k: snapshot(x, depth + 1) for k, x in v.items()}
    if isinstance(v, Table):
        return Table(v.ordered, v.ks,
                     {k: snapshot(x, depth + 1) for k, x in v.at.items()})
    return v


def own(v, types):
    """A plain value is copied; a linear one moves (law 11).

    Called wherever a value comes to be held under another name: a
    binding, an assignment, a field of a new record, an element of a
    list, a parameter its function writes. Without it a write through one
    name changes what another holds, no `where` is re-run for it, and
    the prover — which has only ever had values — proves something the
    program does not do."""
    if any(True for _ in linear_within(v, "", types)):
        return v
    return snapshot(v)


@contextmanager
def scope(env, names):
    """Names bound in here end here. Assignments to outer ones stay."""
    saved, missing = [], object()

    def bind(name, v):
        saved.append((name, env.get(name, missing)))
        env[name] = v
    for name, v in names.items():
        bind(name, v)
    try:
        yield bind
    finally:
        for name, prev in reversed(saved):
            if prev is missing:
                env.pop(name, None)
            else:
                env[name] = prev


def truthy(v):
    return bool(v)


def show(n):
    if isinstance(n, Lit):
        return repr(n.value)
    if isinstance(n, Name):
        return n.id
    if isinstance(n, Bin):
        return f"{show(n.l)} {n.op} {show(n.r)}"
    if isinstance(n, Un):
        return f"{n.op}{show(n.e)}"
    if isinstance(n, Call):
        return f"{show(n.fn)}({', '.join(show(a) for a in n.args)})"
    if isinstance(n, FieldGet):
        return f"{show(n.obj)}.{n.name}"
    if isinstance(n, Index):
        return f"{show(n.obj)}[{show(n.key)}]"
    if isinstance(n, Quant):
        src = n.src.name if n.over_type else show(n.src)
        sep = ": " if n.over_type else " in "
        return f"{n.kind} {n.var}{sep}{src} :: {show(n.pred)}"
    return type(n).__name__


def scatter(seed, key, mask):
    """A row for `key`, from 0 to `mask`: all that is promised, and that the
       same three give the same row. hew_scatter in hewc.py is this. Seed 0
       keeps neighbours together, and is poor on some patterns. Any other
       stirs every bit."""
    if isinstance(key, Record):
        # A record's fields one after another, by name. The seed is in every
        # step, or two that met without it would meet whatever it was.
        h, m = 0, 2**64 - 1
        for _, x in sorted(key.fields.items()):
            if seed == 0:
                h = ((h ^ x & m) * 11400714819323198485) & m
                h ^= h >> 32
            else:
                h = scatter(seed ^ h * 11400714819323198485 & m, x & m,
                            2**32 - 1)
        return h & mask
    if seed == 0:
        x = key ^ key >> 7
    else:
        def fold(v):
            return (v ^ v >> 32) & 0xffffffff
        k = key ^ seed
        x = fold((fold((k & 0xffffffff) * 2654435769)
                  ^ fold((k >> 32) * 2246822519)) * 3266489917)
    return x & mask


def ranked(v):
    """What Python can put in order: a record's fields, as declared, which is
       how one is held."""
    return tuple(v.fields.values()) if isinstance(v, Record) else v


class Table:
    """A `map` or an `ordered`: a value, so whatever changes one makes
       another. A map's keys are in slots, and `keys` gives them in that
       order, which is the compiler's too: a new key takes the next slot, and
       the last key takes the slot of one that goes."""
    @staticmethod
    def called(k):
        """What Python can look a key up by."""
        return tuple(sorted(k.fields.items())) if isinstance(k, Record) else k

    def __init__(self, ordered, ks=(), at=()):
        self.ordered, self.ks, self.at = ordered, list(ks), dict(at)

    def __len__(self):
        return len(self.ks)

    def __eq__(self, other):
        # Equal ones answer alike whatever is asked, and `keys` is asked.
        return isinstance(other, Table) and self.ks == other.ks \
            and self.at == other.at

    def __repr__(self):
        return "{" + ", ".join(
            f"{k}: {self.at[self.called(k)]!r}" for k in self.ks) + "}"

    def __setitem__(self, k, v):
        """A value that was lent, handed back."""
        self.at[self.called(k)] = v

    def __getitem__(self, k):
        return self.at[self.called(k)]

    def has(self, k):
        return self.called(k) in self.at

    def keep(self, k, v):
        out = Table(self.ordered, self.ks, self.at)
        if not out.has(k):
            if len(out.ks) >= MOST_KEYS:
                raise LookupError("`keep` in a map with no room for one more")
            if self.ordered:
                bisect.insort(out.ks, k, key=ranked)
            else:
                out.ks.append(k)
        out[k] = v
        return out

    def forget(self, k):
        out = Table(self.ordered, self.ks, self.at)
        if out.has(k):
            del out.at[self.called(k)]
            i = out.ks.index(k)
            if self.ordered:
                del out.ks[i]
            else:
                last = out.ks.pop()
                if i < len(out.ks):
                    out.ks[i] = last
        return out

    def keys(self):
        return [snapshot(k) for k in self.ks]

    def lowest(self):
        if not self.ks:
            raise LookupError("the lowest key of an empty map")
        return self.ks[0]

    def highest(self):
        if not self.ks:
            raise LookupError("the highest key of an empty map")
        return self.ks[-1]

    def key_above(self, k):
        i = bisect.bisect_right(self.ks, ranked(k), key=ranked)
        if i == len(self.ks):
            raise LookupError(f"no key is above {k}")
        return self.ks[i]

    def key_below(self, k):
        i = bisect.bisect_left(self.ks, ranked(k), key=ranked)
        if i == 0:
            raise LookupError(f"no key is below {k}")
        return self.ks[i - 1]


BUILTINS = {
    **{name: None for name in MAP_OPS},     # methods of a Table, done apart
    "scatter": scatter,
    "len": lambda x: len(x),
    "abs": abs,
    "min": min,
    "max": max,
    "popcount": lambda x: bin(x).count("1"),
    "set": lambda *xs: set(xs),
    "empty": lambda x: len(x) == 0,
    # Total by saturation, not by precondition: a shift off the end of a
    # u32 is 0, which is what the hardware would give you and what the
    # only caller (netmask, at shift 32) already relied on. A builtin a
    # specification may call must be defined on every input.
    "shl": lambda a, b: 0 if b < 0 or b >= 32 else (a << b) & 0xFFFFFFFF,
    "append": lambda xs, x: xs + [x],
    # Here memory is the host's and is not counted, so there is always room
    # up to the length a list can have. A program may not rely on that.
    "make_room": lambda xs, n: len(xs) + n < 1 << 32,
    "pair": lambda a, b: (a, b),
    "triple": lambda a, b, c: (a, b, c),
    # `push`, `pop`, `set_at`, `truncate` and `at` were deleted. A list
    # reachable from a refined record could be mutated in place, and the
    # record's `where` had no way to learn of it; `append` returns a new
    # list, so there is nothing to re-check. `at` was partial.
    "shr": lambda a, b: 0 if b < 0 or b >= 32 else a >> b,
    "sqrt": hewfloat.sqrt,
    "to_bits": hewfloat.to_bits,
    "f32_from_bits": hewfloat.f32_from_bits,
    "f64_from_bits": hewfloat.f64_from_bits,
    **{t: partial(hewfloat.convert, name=t) for t in FLOATS},
    **{t: partial(hewfloat.to_integer, width=w, signed=t in SIGNED)
       for t, w in INTS.items()},
}
