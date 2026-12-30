#!/usr/bin/env python3
"""hew — the C backend.

    python3 interpreter/hewc.py FILE.hew FN OUT      compile FN and what it calls
    OUT ARGS...                                      run it

`fn main() -> u8` prints nothing but what it writes, and its result is the
exit status. Any other entry point prints its result.

If OUT ends in `.c` the C is written and not compiled. Anything after OUT is
for the C compiler, and starts with -D. `-DHEW_MEMORY` is a program that says
on standard error, when it ends, what it held when it held the most, by line.

Only a program whose every obligation is PROVED is compiled, and that is
why no check is emitted: each contract, bound, overflow and measure was
settled before this file ran. The one exception is the entry function's
`requires`. Its arguments come from outside, where nobody proved
anything, so they are checked on the way in.

What cannot be compiled is refused by name. It is never approximated.

Values are values (law 11). A type holding a list owns heap storage, and
`own` below is the only place a copy is decided on. Storage belongs to a
local or a temporary, all of which live at function scope, so a loop
that rebinds a list reuses its buffer. A copy is skipped where nothing
can observe it: a temporary is moved, so is a local at its last use, and
`xs = append(xs, e)` writes in place. So is an argument its caller has done
with: a function that would copy a parameter is compiled a second time, for
such calls, as one that may take it. And after `let r = g`, what is read of
`g` is read from `r` while they are still the same, so `g` dies there if it
can. A sum that can contain itself is a
pointer to a node of its own.
"""
import copy
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewast import (Assign, Bin, Block, Call, FieldGet, FnDecl, Hold, Serve, Task, Within,     # noqa: E402
                    If, Index, Let, Lit, Match, Name, Quant, Range, RecordLit, Return,
                    Un, While, at)
from hewcore import id_of, with_cores                                        # noqa: E402
from hewdead import exactly, prune                                                   # noqa: E402
from hewmod import STD, ModuleError, program, standard                             # noqa: E402
from hewpart import parts                                                    # noqa: E402
from hewrun import Interp, root, walk                                   # noqa: E402
from hewtype import (App, FLOAT_COMPARE, FLOAT_OPS, FLOATS, INTS, MAP_OPS,           # noqa: E402
                     MAPS, Named, Prim, Ref, SIGNED, TypeChecker, holds,
                     is_float, key_fields, resolve, strip,
                     underlying)

U32, BOOL = Prim("u32"), Prim("bool")
# A float operation is rounded once, wherever it runs. `-march=native` brings
# fused multiply-add, which GNU C puts in by itself unless told not to.
CC = ["cc", "-O3", "-march=native", "-std=gnu11", "-ffp-contract=off",
      "-fno-math-errno"]


class Refused(Exception):
    pass


def is_num(t):
    """An integer type, or the value of a literal that has none yet."""
    return type(t) is int or (isinstance(t, Prim) and t.name in INTS)


def signed(t):
    return t < 0 if type(t) is int else t.name in SIGNED


def signed_op(t):
    """`signed`, where it decides how C will convert an operand."""
    return signed(t)


def fits(v, t):
    w = INTS[t.name]
    lo, hi = (-(1 << w - 1), (1 << w - 1) - 1) if signed(t) else (0, (1 << w) - 1)
    return lo <= v <= hi


def concrete(t):
    """The type a literal takes when nothing else says."""
    if type(t) is not int:
        return t
    for name in ("u32", "i64", "u64"):
        if fits(t, Prim(name)):
            return Prim(name)
    raise Refused(f"{t} fits no integer type")


def join(a, b):
    """The type of `a op b`: the checker's rule, with literals by value."""
    if type(a) is int:
        return concrete(a) if type(b) is int else b
    if type(b) is int:
        return a
    return a if INTS[a.name] >= INTS[b.name] else b


class Local:
    """`movable` marks storage this function owns, so whose value may be
       taken at its last use."""
    def __init__(self, c, ty, movable=False):
        self.c, self.ty, self.movable = c, ty, movable


class Deaths:
    """Which uses of a name are its last, found by walking backwards with
       the set of names still wanted. `last` holds the id of each such node.

       Every doubt is settled by calling a name wanted, which costs a copy
       and never a value. So a name bound twice in a function is never
       taken to die where one of them is written, and an operand counts as
       wanted until every operand after it has run, because C may read it
       that late.

       A field of a named record is followed by itself, as (name, field),
       so that `let xs = input.bytes` takes the bytes though `input.whole`
       is still to be read. Wanting the name wants every field of it, and
       a name is dead only when all of its fields are."""
    def __init__(self, fn):
        self.last, bound = set(), [p.name for p in fn.params]
        for n in walk(fn.body):
            if isinstance(n, Let):
                bound.append(n.name)
            elif isinstance(n, Match):
                bound += self.binders(n)
        self.once = {b for b in bound if bound.count(b) == 1}
        self.go(fn.body, frozenset())

    @staticmethod
    def binders(n):
        return [nm for _, binds, _ in n.arms for _, nm in binds]

    @staticmethod
    def names(ns):
        return frozenset(x.id for n in ns for x in walk(n)
                         if isinstance(x, Name))

    @staticmethod
    def reads(n):
        """What an operand reads: fields by themselves where it can."""
        out, todo = set(), [n]
        while todo:
            n = todo.pop()
            if isinstance(n, (list, tuple)):
                todo += n
            elif isinstance(n, FieldGet) and isinstance(n.obj, Name):
                out.add((n.obj.id, n.name))
            elif isinstance(n, Name):
                out.add(n.id)
            elif hasattr(n, "__dataclass_fields__"):
                todo += [getattr(n, f) for f in n.__dataclass_fields__]
        return frozenset(out)

    @staticmethod
    def wanted(live, name, field=None):
        return name in live or (
            (name, field) in live if field is not None else
            any(isinstance(x, tuple) and x[0] == name for x in live))

    def without(self, live, names):
        gone = self.once.intersection(names)
        return frozenset(x for x in live
                         if (x[0] if isinstance(x, tuple) else x) not in gone)

    def keep_fields(self, n):
        """Never take a field that is read here: it is being written, or
           looked into while its parts are lent."""
        self.last.difference_update(id(x) for x in walk(n)
                                    if isinstance(x, FieldGet))

    def seq(self, ns, live):
        """Operands, evaluated left to right and read at the end."""
        for i in reversed(range(len(ns))):
            self.go(ns[i], live | self.reads(ns[:i]))
            live |= self.reads(ns[i])
        return live

    def go(self, n, live):
        """What is wanted before `n`, given what is wanted after it."""
        if n is None or isinstance(n, Lit):
            return live
        if isinstance(n, Name):
            (self.last.discard if self.wanted(live, n.id)
             else self.last.add)(id(n))
            return live | {n.id}
        if isinstance(n, (Un, Return)):
            return self.go(n.e, live)
        if isinstance(n, Bin):
            return self.seq([n.l, n.r], live)
        if isinstance(n, FieldGet):
            if not isinstance(n.obj, Name):
                return self.go(n.obj, live)
            x = n.obj.id
            (self.last.discard if self.wanted(live, x, n.name)
             else self.last.add)(id(n))
            (self.last.discard if self.wanted(live, x)
             else self.last.add)(id(n.obj))
            return live | {(x, n.name)}
        if isinstance(n, Index):
            return self.seq([n.obj, n.key], live)
        if isinstance(n, RecordLit):
            return self.seq([e for _, e in n.fields], live)
        if isinstance(n, Call):
            return self.seq(n.args, live)
        if isinstance(n, Block):
            for s in reversed(n.stmts):
                live = self.go(s, live)
            return live
        if isinstance(n, If):
            return self.go(n.cond, self.go(n.then, live)
                           | self.go(n.els, live))
        if isinstance(n, Match):
            before = frozenset().union(*(self.go(b, live)
                                         for _, _, b in n.arms))
            before = self.go(n.scrut, self.without(before, self.binders(n)))
            self.keep_fields(n.scrut)
            return before
        if isinstance(n, Let) and n.handler is None:
            return self.go(n.value, self.without(live, [n.name]))
        if isinstance(n, Assign):
            if isinstance(n.target, Name):
                live = self.without(live, [n.target.id])
            else:
                live = self.go(n.target, live) | self.names([n.target])
                self.keep_fields(n.target)
            return self.go(n.value, live)
        if isinstance(n, While):
            body = frozenset()
            while True:         # each pass wants more, and the last decides
                head = self.go(n.cond, live | body)
                again = self.go(n.body, head)
                if again == body:
                    return head
                body = again
        # Nothing the emitter accepts. Take nothing.
        for x in walk(n):
            self.last.discard(id(x))
        return live | self.names([n])


class Renamed:
    """`fn`, where `let r = g` is the end of `g` if it can be. Until a field
       of `r` is written it is what that field of `g` is, so it is read from
       there. If anything of `g` is wanted that `r` no longer has, or `g` is
       written, all is left as it was: this only ever saves a copy."""
    def __init__(self, fns, interp):
        self.fns, self.interp = fns, interp

    def __call__(self, fn):
        if fn.body is None or not self.pairs(fn):
            return fn
        fn = copy.deepcopy(fn)
        for rest, new, old in self.pairs(fn):
            self.new, self.old, self.found = new, old, []
            if old not in self.interp.writes(rest) \
                    and self.go(rest, frozenset()) is not None:
                for n in self.found:
                    n.id = new
        return fn

    @staticmethod
    def pairs(fn):
        """[(what follows it, r, g)] for each `let r = g`, where neither is
           the name of anything else."""
        bound = [p.name for p in fn.params]
        lent = {p.name for p in fn.params if p.ty.name.startswith("&mut")}
        for n in walk(fn.body):
            if isinstance(n, Let):
                bound.append(n.name)
            elif isinstance(n, Match):
                bound += Deaths.binders(n)
        return [(Block(n.stmts[i + 1:]), x.name, x.value.id)
                for n in walk(fn.body) if isinstance(n, Block)
                for i, x in enumerate(n.stmts)
                if isinstance(x, Let) and x.handler is None and x.ty is None
                and isinstance(x.value, Name) and x.value.id not in lent
                and bound.count(x.name) == bound.count(x.value.id) == 1]

    def changed(self, n):
        """The fields of the new name that `n` may write. "" is all."""
        out = set()
        for x in walk(n):
            places = [x.target] if isinstance(x, Assign) else []
            if isinstance(x, Call) and isinstance(x.fn, Name) \
                    and x.fn.id in self.fns:
                places = [a for p, a in zip(self.fns[x.fn.id].params, x.args)
                          if p.ty.name.startswith("&mut")]
            for t in places:
                part = ""
                while isinstance(t, (FieldGet, Index)):
                    part, t = getattr(t, "name", ""), t.obj
                if isinstance(t, Name) and t.id == self.new:
                    out.add(part)
        return frozenset(out)

    def go(self, n, gone):
        """Which fields differ after `n`, given those that did before it. None
           if it wants one of them as it was."""
        if isinstance(n, Block):
            return self.each(n.stmts, gone)
        if isinstance(n, Let) and n.handler is None:
            return self.go(n.value, gone)
        if isinstance(n, Assign):
            gone = self.go(n.value, gone)
            if gone is None:
                return None
            gone |= self.changed(n)
            return gone if self.reads(n.target, gone) else None
        if isinstance(n, (If, Match)):
            gone = self.go(n.cond if isinstance(n, If) else n.scrut, gone)
            arms = [n.then, n.els] if isinstance(n, If) \
                else [b for _, _, b in n.arms]
            if gone is None:
                return None
            after = [self.go(b, gone) for b in arms if b is not None]
            return None if None in after else gone.union(*after)
        if isinstance(n, While):
            gone |= self.changed(n)
            return self.each([n.cond, n.body], gone)
        # Its operands may be read as late as the last of them is written.
        gone |= self.changed(n)
        return gone if self.reads(n, gone) else None

    def each(self, ns, gone):
        for n in ns:
            gone = self.go(n, gone)
            if gone is None:
                return None
        return gone

    def reads(self, n, gone):
        """Can all that `n` reads of the old name be read from the new?"""
        todo = [n]
        while todo:
            n = todo.pop()
            if isinstance(n, (list, tuple)):
                todo += n
            elif isinstance(n, FieldGet) and isinstance(n.obj, Name) \
                    and n.obj.id == self.old:
                if n.name in gone or "" in gone:
                    return False
                self.found.append(n.obj)
            elif isinstance(n, Name) and n.id == self.old:
                if gone:
                    return False
                self.found.append(n)
            elif isinstance(n, Call):
                todo += n.args
            elif hasattr(n, "__dataclass_fields__"):
                todo += [getattr(n, f) for f in n.__dataclass_fields__]
        return True


class Val:
    """A C expression and its hew type. `temp` marks an owned temporary,
       whose storage may be taken. `place` marks one that can be lent.
       `lits` is every value it could hold, when all are literals: it has
       no width of its own yet, exactly as one literal has none. `made`
       marks what a call gave, which nothing is kept in for another time."""
    def __init__(self, c, ty, temp=False, place=False, lits=None, made=False):
        self.c, self.ty, self.temp, self.place = c, ty, temp, temp or place
        self.made, self.flat = made, None
        self.lits = [ty] if type(ty) is int else lits


# As many bytes of a list as are kept in the record that it is a field of.
FLAT = 4096


def set_lengths(decls, checker):
    """{(record, field): how many} for each list whose type says how many are
       in it, and whose storage nothing here grows or replaces. And those of
       them that are somewhere moved out, which would be a copy."""
    types, found = checker.types, checker.tc.found
    fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
    out = {}
    for d in types.values():
        if d.kind == "record":
            says = {f: n for w in d.where for f, n in exactly(w)}
            for f in d.fields:
                t = resolve(f.ty, types, "", [])
                n = says.get(f.name)
                while isinstance(t, Named) and types[t.name].kind == "alias":
                    n = n or dict(x for w in types[t.name].where
                                  for x in exactly(w)).get("this")
                    t = resolve(types[t.name].base, types, "", [])
                if n and isinstance(t, App) and t.name == "list":
                    out[d.name, f.name] = n
    if not out:
        return out, set()

    def of(n):
        """The fields that `n` could be, if it is one."""
        if not isinstance(n, FieldGet):
            return []
        t = found.get(id(n.obj))
        t = strip(t) if t is not None else None
        while isinstance(t, Named) and types[t.name].kind == "alias":
            t = strip(resolve(types[t.name].base, types, "", []))
        return [k for k in out if k[1] == n.name
                and (not isinstance(t, Named) or k[0] == t.name)]

    # What is lent, so that it can be written: to which parameter of what.
    grown, lent, lost, moved = set(), [], set(), set()
    for fn in fns.values():
        for n in walk(fn.body):
            if isinstance(n, (Task, Hold, Serve)):
                return {}, moved        # which pass things their own way
            if isinstance(n, Block):
                for a, b in zip(n.stmts, n.stmts[1:]):
                    if isinstance(a, Let) and isinstance(b, Assign) \
                            and same_place(b.target, a.value):
                        moved.update(of(a.value))
            if isinstance(n, Assign):
                if isinstance(n.target, Name):
                    grown.add((fn.name, n.target.id))
                elif isinstance(n.value, Call) and isinstance(n.value.fn, Name) \
                        and n.value.fn.id == "append":
                    lost.update(of(n.target))
            if not isinstance(n, Call):
                continue
            to = fns.get(n.fn.id) if isinstance(n.fn, Name) else None
            for i, a in enumerate(n.args):
                if to is None:
                    away = not isinstance(n.fn, Name) or n.fn.id == "make_room"
                elif to.params[i].ty.name.startswith("&mut"):
                    away = to.body is None
                    lent.append((fn.name, a, (to.name, to.params[i].name)))
                else:
                    continue
                if away:
                    lost.update(of(a))
                    if isinstance(a, Name):
                        grown.add((fn.name, a.id))
    more = True
    while more:
        more = False
        for f, a, to in lent:
            if to in grown and isinstance(a, Name) and (f, a.id) not in grown:
                grown.add((f, a.id))
                more = True
    for _, a, to in lent:
        if to in grown:
            lost.update(of(a))
    return {k: n for k, n in out.items() if k not in lost}, moved


class Emitter:
    def __init__(self, decls, checker, path):
        decls, checker, self.ends = with_cores(decls, checker, path)
        self.path, self.quiet, self.in_fn = path, False, "main"
        self.types = checker.types
        self.checker = checker
        self.sizes, self.moved = set_lengths(decls, checker)
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        interp = Interp(decls, path)
        again = Renamed(self.fns, interp)
        decls = [again(d) if isinstance(d, FnDecl) else d for d in decls]
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        interp = Interp(decls, path)
        self.written, self.writes = interp.written, interp.writes
        self.outs = set()                # each `let` that takes what it names
        self.tc = TypeChecker(checker)
        self.structs, self.struct_c, self.flats = {}, [], {}
        self.held, self.late, self.nest, self.deep = {}, [], 0, False
        self.libs, self.shown = [], set()
        self.tasks = []                  # the C of each line of a `together`
        self.fn_c, self.done, self.protos = [], {}, []
        self.serves = 0                  # how many `serve`s
        self.talks = False               # or if anything talks to one
        self.asks = 0                    # and of each ask, and each `hold`
        self.undoes, self.end_c = {}, []  # what discharges each type, and its C
        self.holding = any(d.linear and not self.released(d)
                           for d in self.types.values()) or any(
            isinstance(n, Hold) for f in self.fns.values()
            for n in walk(f.body))
        self.wants = {}
        self.steers, self.strides, self.halves = set(), {}, {}
        self.find_steers()
        self.find_strides()
        self.find_halves()
        self.line = 0

    def refuse(self, why):
        raise Refused(f"{at(self.path, self.line)}: cannot compile {why}")

    # ── types
    def norm(self, t, within=()):
        if type(t) is int:
            return t
        if t in within:
            self.refuse(f"{t}, which contains itself with no sum type between")
        within += (t,)
        t = underlying(strip(t), self.types)
        return App(t.name, tuple(self.norm(a, within) for a in t.args)) \
            if isinstance(t, App) else t

    def fields(self, t):
        return [(f.name, self.norm(self.tc.field_ty[(t.name, f.name)]))
                for f in self.types[t.name].fields]

    def owning(self, t):
        """Does a value of this type hold heap storage?"""
        t = self.norm(t)
        if holds(t):
            return False                # where it is, and not what is there
        if isinstance(t, App) or self.boxed(t):
            return True
        if isinstance(t, Named) and self.types[t.name].kind == "record":
            return any(self.owning(p) for f, p in self.fields(t)
                       if not self.flat(t, f))
        return isinstance(t, Named) and any(self.owning(p)
                                            for p in self.parts(t))

    # A list in a record is stored in the record, if its type says how long it
    # is, nothing changes that, it holds no storage, and it is not large. So
    # it is not somewhere else that has to be waited for, twice.
    def flat(self, t, f):
        """How many are in the field `f` of `t`, if they are in it. Or 0."""
        key = t.name, f
        n = self.sizes.get(key, 0)
        if not n or key in self.flats:
            return self.flats.get(key, 0)
        self.flats[key] = 0             # if it is asked of itself
        e = self.norm(dict(self.fields(t))[f]).args[0]
        if not self.owning(e) and n * self.bytes(e) <= (
                FLAT // 16 if key in self.moved else FLAT):
            self.flats[key] = n
        return self.flats[key]

    def bytes(self, t):
        """No less than one of these takes. It holds no storage."""
        t = self.norm(t)
        if isinstance(t, Prim):
            return 1 if t == BOOL else (INTS | FLOATS)[t.name] // 8
        if self.is_sum(t) or not isinstance(t, Named):
            return 8 + sum(map(self.bytes, self.parts(t))) \
                if isinstance(t, Named) else FLAT + 1
        return sum((self.flat(t, f) or 1) * self.bytes(
            p.args[0] if self.flat(t, f) else p) for f, p in self.fields(t))

    def lends(self, t):
        """Is it passed by where it is? What holds a list was, wherever the
           list is now, and may be large."""
        t = self.norm(t)
        return self.owning(t) or isinstance(t, Named) and not holds(t) \
            and self.types[t.name].kind == "record" and any(
                self.flat(t, f) or self.lends(p) for f, p in self.fields(t))

    def within_it(self, o, f, ty, n):
        """The field `f` of `o`, whose `n` are in it, as a list."""
        ty = self.norm(ty)
        v = Val(f"(({self.ctype(ty)}){{({self.ctype(ty.args[0])} *)"
                f"{o}.m_{f}.at, {n}, {n}}})", ty, place=True)
        v.flat = f"{o}.m_{f}.at", n
        return v

    def variants(self, t):
        """[(variant, [payload types])], in order. A tag is a position."""
        return [(vn, [self.norm(p) for p in self.tc.variant_payload[vn]])
                for vn, _ in self.types[t.name].variants]

    def parts(self, t):
        """The types a value of this type is made of."""
        if self.is_map(t):
            return [self.core(t)]
        if isinstance(t, App):
            return [self.norm(a) for a in t.args]
        if not isinstance(t, Named):
            return []
        if self.types[t.name].kind == "sum":
            return [p for _, ps in self.variants(t) for p in ps]
        return [f for _, f in self.fields(t)]

    def inside(self, t, through=lambda p: True):
        """Every type a value of this type can hold, itself included only
           if it can hold another."""
        seen, todo = set(), self.parts(t)
        while todo:
            p = todo.pop()
            if p not in seen:
                seen.add(p)
                if through(p):
                    todo += self.parts(p)
        return seen

    def ring(self, t):
        """The types that `t` can hold and that can hold `t`: empty unless
           it can contain itself."""
        if t not in self.held:
            self.held[t] = {p for p in self.inside(t) if t in self.inside(p)}
        return self.held[t]

    def is_map(self, t):
        return isinstance(t, App) and t.name in MAPS

    def core(self, t, name=None):
        """The type a map is, or another that its code has."""
        return Named((name or ("Map" if t.name == "map" else "Ordered"))
                     + self.ends[t])

    def is_sum(self, t):
        return isinstance(t, Named) and self.types[t.name].kind == "sum"

    def boxed(self, t):
        """A sum that can contain itself is a pointer to a node. Every other
           type on the ring reaches itself through one of those."""
        return self.is_sum(t) and bool(self.ring(t))

    def ctype(self, t):
        t = self.norm(concrete(t))
        if isinstance(t, Prim):
            if t == BOOL:
                return "bool"
            if t.name in FLOATS:
                return "float" if t.name == "f32" else "double"
            if t.name in INTS:
                return ("int" if signed(t) else "uint") + f"{INTS[t.name]}_t"
            self.refuse(f"the type {t}")
        if holds(t):
            return "hew_standing"
        if self.is_map(t):
            return self.ctype(self.core(t))
        if t in self.structs:
            return self.structs[t]
        if self.nest:
            return self.declare(t)
        self.nest = 1
        try:
            name = self.declare(t)
            while self.late:
                self.node_type(*self.late.pop())
            return name
        finally:
            self.nest = 0

    def owed(self, t):
        """Is it linear, with a discharge that is the program's own? Then
           whatever ends early has to find it, wherever it has got to."""
        t = self.norm(t)
        d = self.types.get(t.name) if isinstance(t, Named) else None
        return d is not None and d.linear and not self.released(d)

    def ending(self, t):
        """What discharges a `t` that somebody had when they ended."""
        t = self.norm(t)
        if t not in self.undoes:
            fn = self.fns[self.types[t.name].discharge]
            params, ret = self.tc.fn_sig[fn.name]
            if len(params) != 1 or isinstance(params[0], Ref):
                self.refuse(f"{t}: {fn.name} does not take it and nothing else")
            name = self.undoes[t] = f"hew_end{len(self.undoes)}"
            self.deep = True
            self.protos.append(f"static void {name}(void *v);")
            f, c, r = self.function(fn), self.ctype(t), self.ctype(ret)
            free = f" {r}_free(&r);" if self.owning(ret) else " (void)r;"
            self.end_c.append(
                f"static void {name}(void *v) {{\n    {c} *a = v;\n"
                f"    a->h.ending = true;\n"
                f'    HEW_DEEP({f}_stack, "{fn.name}");\n'
                f"    {r} r = {f}({'' if self.owning(t) else '*'}a);{free}\n}}")
        return self.undoes[t]

    def declare(self, t):
        for p in t.args if isinstance(t, App) else self.parts(t):
            if self.owed(p):
                self.refuse(f"{t}, which holds a {p}: that has to be "
                            f"discharged, and is held by a name only")
        ring = self.ring(t)
        if not self.is_sum(t) and \
                t in self.inside(t, lambda p: not self.is_sum(p)):
            self.refuse(f"{t}, which contains itself with no sum type "
                        f"between")
        free, copy = self.verbs(ring)
        if isinstance(t, Named):
            d = self.types[t.name]
            if d.kind == "sum" and not d.linear:
                return self.box_type(t) if ring else self.sum_type(t)
            if d.kind != "record":
                self.refuse(f"{t}: only plain records and sums are supported")
            fs = [(self.ctype(ft), fn, ft) for fn, ft in self.fields(t)]
            name = self.structs[t] = f"R{len(self.structs)}"
            flat = {f: self.flat(t, f) for _, f, _ in fs}
            body = " ".join(
                f"struct {{ {self.ctype(ft.args[0])} at[{flat[f]}]; }} m_{f};"
                if flat[f] else f"{c} m_{f};" for c, f, ft in fs) or "char none;"
            if self.owed(t):
                body = "struct hew_held h; " + body
            # A map's entry is an 8-byte key and a 4-byte number, and would
            # be 16. Nothing is lent the key, which is all that may not be.
            tight = t.name.startswith("Entry@") and any(
                is_num(ft) and INTS[ft.name] == 64 for _, _, ft in fs)
            self.struct_c.append(
                f"typedef struct {'__attribute__((packed, aligned(4))) ' * tight}{{ {body} }} {name};   // {t}")
            if self.owning(t):
                own = [(f, c) for c, f, ft in fs
                       if self.owning(ft) and not flat[f]]
                rest = [f for _, f, _ in fs if f not in dict(own)]
                ty = dict(self.fields(t))
                self.struct_c.append(
                    f"static void {name}_{free(t)}({name} *a) {{ "
                    + " ".join(f"{c}_{free(ty[f])}(&a->m_{f});"
                               for f, c in own) + " }\n"
                    f"static void {name}_{copy(t)}({name} *a, const {name} *b) {{ "
                    + " ".join([f"{c}_{copy(ty[f])}(&a->m_{f}, &b->m_{f});"
                                for f, c in own]
                               + [f"a->m_{f} = b->m_{f};" for f in rest]
                               + ["a->h = b->h;"] * self.owed(t)) + " }")
                if ring:
                    self.struct_c.append(DRAINED.replace("NAME", name))
            show = f'printf("{t} {{");'
            for i, (c, f, ft) in enumerate(fs):
                show += f' printf("{", " if i else ""}{f}: ");' \
                        + self.show(self.within_it("(*a)", f, ft, flat[f]).c
                                    if flat[f] else f"a->m_{f}", ft)
            self.struct_c.append(f"static void {name}_show(const {name} *a) "
                                 f"{{ {show} printf(\"}}\"); }}")
            return name
        if isinstance(t, App) and t.name == "list":
            et = self.norm(t.args[0])
            e = self.ctype(et)
            name = self.structs[t] = f"L{len(self.structs)}"
            deep = self.owning(et)
            each = f"for (uint32_t i = 0; i < a->cap; i++) {e}_{free(et)}(&a->at[i]);" \
                if deep else ""
            fill = f"for (uint32_t i = 0; i < b->len; i++) " \
                   f"{e}_{copy(et)}(&a->at[i], &b->at[i]);" if deep else \
                   f"if (b->len) memcpy(a->at, b->at, b->len * sizeof({e}));"
            self.struct_c.append(f"""\
typedef struct {{ {e} *at; uint32_t len, cap; }} {name};   // {t}
static void {name}_{free(t)}({name} *a) {{ {each} hew_put(a->at, (size_t)a->cap * sizeof({e})); }}
static void {name}_room({name} *a, uint32_t n) {{
    if (n <= a->cap) return;
    a->at = hew_grow(a->at, &a->cap, n, sizeof({e}), {int(deep)});
}}
__attribute__((unused)) static bool {name}_make_room({name} *a, uint32_t n) {{
    if ((uint64_t)a->len + n <= a->cap) return true;
    void *p = hew_make_room(a->at, &a->cap, a->len, n, sizeof({e}), {int(deep)});
    if (!p) return false;
    a->at = p;
    return true;
}}
static inline void {name}_{copy(t)}({name} *a, const {name} *b) {{
    if (a == b) return;
    {name}_room(a, b->len);
    {fill}
    a->len = b->len;
}}
static void {name}_show(const {name} *a) {{
    printf("[");
    for (uint32_t i = 0; i < a->len; i++) {{
        if (i) printf(", ");
        {self.show("a->at[i]", et)}
    }}
    printf("]");
}}""")
            if ring:
                self.struct_c.append(DRAINED.replace("NAME", name))
            return name
        self.refuse(f"the type {t}")

    @staticmethod
    def verbs(ring):
        """What a type's own `free` and `copy` call for a part. One on the
           same ring is put off (`drop`, `dup`) and not descended into, so
           the depth of a value is never the depth of the C stack."""
        return (lambda p: "drop" if p in ring else "free",
                lambda p: "dup" if p in ring else "copy")

    def payloads(self, t):
        """A sum's variants with their C types, the C union that holds them,
           and the `switch` that frees and the one that copies them."""
        vs = [(vn, ps, [self.ctype(p) for p in ps])
              for vn, ps in self.variants(t)]
        union = " ".join("struct { " + " ".join(
            f"{c} m{i};" for i, c in enumerate(cs)) + f" }} v{k};"
            for k, (_, _, cs) in enumerate(vs) if cs)
        free, copy = self.verbs(self.ring(t))

        def cases(tag, line):
            out = ""
            for k, (_, ps, cs) in enumerate(vs):
                do = " ".join(filter(None, (
                    line(c, f"u.v{k}.m{i}", p)
                    for i, (p, c) in enumerate(zip(ps, cs)))))
                out += f"case {k}: {do} break; " if do else ""
            return f"switch ({tag}) {{ {out}default: break; }}"
        return vs, f"union {{ {union} }} u; " * bool(union), \
            lambda tag: cases(tag, lambda c, f, p: self.owning(p)
                              and f"{c}_{free(p)}(&a->{f});"), \
            lambda tag: cases(tag, lambda c, f, p:
                              f"{c}_{copy(p)}(&a->{f}, &b->{f});"
                              if self.owning(p) else f"a->{f} = b->{f};")

    def sum_type(self, t):
        """A tag and a union. All zeroes is the first variant holding
           nothing, so a slot that will hold a sum starts as an empty one."""
        vs, union, free, copy = self.payloads(t)
        name = self.structs[t] = f"S{len(self.structs)}"
        self.struct_c.append(f"typedef struct {{ uint32_t tag; {union}}} "
                             f"{name};   // {t}")
        if self.owning(t):
            self.struct_c.append(f"""\
static void {name}_free({name} *a) {{ {free("a->tag")} }}
static void {name}_copy({name} *a, const {name} *b) {{
    if (a == b) return;
    if (a->tag != b->tag) {{ {name}_free(a); *a = ({name}){{0}}; }}
    a->tag = b->tag;
    {copy("a->tag")}
}}""")
        self.struct_c.append(f"static void {name}_show(const {name} *a) {{ "
                             + self.show_sum(vs, "a->tag", "a->u.v{}.m{}")
                             + " }")
        return name

    def box_type(self, t):
        """A pointer. Its node comes later, once everything that can be in
           one has been declared."""
        name = self.structs[t] = f"S{len(self.structs)}"
        self.struct_c.append(
            f"typedef struct {name}_node *{name};   // {t}\n"
            f"static inline void {name}_drop({name} *a);\n"
            f"static inline void {name}_dup({name} *a, const {name} *b);\n"
            f"static inline void {name}_free({name} *a);\n"
            f"static void {name}_copy({name} *a, const {name} *b);\n"
            f"static void {name}_show(const {name} *a);")
        self.late.append((t, name))
        return name

    def node_type(self, t, name):
        """One allocation for each value that carries anything. One that does
           not is its tag, in place of the pointer, so NULL is as empty here
           as zero is everywhere else. The node needs a tag only if more
           than one variant can be in it."""
        self.deep = True
        vs, union, free, copy = self.payloads(t)
        full = [k for k, (_, ps, _) in enumerate(vs) if ps]
        many = len(full) > 1
        let_go = re.sub(
            rf"{name}_drop\(&(a->\S+)\);",
            rf"if (!calls) {name}_drop(&\1); else if ({name}_IS_NODE(\1)) "
            rf"{name}_let_go(\1, calls - 1);", free(f"{name}_TAG(a)"))
        self.struct_c.append(f"""\
struct {name}_node {{ {"uint32_t tag; " * many}{union}}};
#define {name}_IS_NODE(p) ((uintptr_t)(p) >= {len(vs)})
#define {name}_TAG(p) ({name}_IS_NODE(p) ? {"(p)->tag" if many else full[0]} \\
    : (uint32_t)(uintptr_t)(p))
HEW_POOL_OF({name})
static inline {name} {name}_new(uint32_t tag) {{
    {name} a = HEW_NODE({name});
    *a = (struct {name}_node){{0}};
    {"a->tag = tag" if many else "(void)tag"};
    return a;
}}
// A tree is let go by calls while it is shallow, which is quicker, and by the
// list below that.
static void {name}_let_go({name} a, unsigned calls) {{
    {let_go}
    HEW_NODE_FREE({name}, a);
}}
static void {name}_free_node(void *p, const void *none) {{
    (void)none;
    {name}_let_go(p, HEW_CALLS);
}}
static void {name}_copy_node(void *to, const void *from) {{
    const struct {name}_node *b = from;
    {name} a = {name}_new({name}_TAG(b));
    *({name} *)to = a;
    {copy(f"{name}_TAG(b)")}
}}
static inline void {name}_drop({name} *a) {{
    if ({name}_IS_NODE(*a)) hew_later({name}_free_node, *a, 0);
}}
static inline void {name}_dup({name} *a, const {name} *b) {{
    if ({name}_IS_NODE(*b)) hew_later({name}_copy_node, a, *b);
    else *a = *b;
}}
static inline void {name}_free({name} *a) {{
    size_t from = hew_njobs;
    if ({name}_IS_NODE(*a)) {name}_let_go(*a, HEW_CALLS);
    hew_finish(from);
}}""" + COPIED.replace("NAME", name))
        self.struct_c.append(f"static void {name}_show(const {name} *a) {{ "
                             f"HEW_DEEP(0, \"printing\"); "
                             + self.show_sum(vs, f"{name}_TAG(*a)",
                                             "(*a)->u.v{}.m{}") + " }")

    def show_sum(self, vs, tag, field):
        out = ""
        for k, (vn, ps, _) in enumerate(vs):
            out += f'case {k}: printf("{vn}{"{" if ps else ""}"); '
            for i, p in enumerate(ps):
                out += f"printf(\"{', ' if i else ''}'_{i}': \"); " \
                    + self.show(field.format(k, i), p) + " "
            out += 'printf("}"); break; ' if ps else "break; "
        return f"switch ({tag}) {{ {out}}}"

    def show(self, c, t):
        """Print a value exactly as the interpreter does."""
        if t == BOOL:
            return f'printf("%s", {c} ? "True" : "False");'
        if is_num(t):
            return f'printf("%lld", (long long){c});' if signed(t) else \
                   f'printf("%llu", (unsigned long long){c});'
        if is_float(t):
            return f"hew_show_{t.name}({c});"
        if self.is_map(t):
            return self.show_map(c, t)
        return f"{self.ctype(t)}_show(&{c});"

    # ── emission
    def emit(self, s):
        if re.search(r"_(room|copy|new)\(", s):
            self.asks_for_memory()
        self.out.append(s)

    def asks_for_memory(self):
        """Say which line does, for HEW_MEMORY. What a map runs on does it for
           whoever wrote the map, so it is their line that is said."""
        if not self.quiet:
            f = os.path.basename(getattr(self.line, "file", None) or self.path)
            self.out.append(f'HEW_FOR("{f}:{int(self.line)} {self.in_fn}");')

    def capture(self, f):
        """Run `f`, returning its value and the statements it emitted."""
        saved, self.out = self.out, []
        try:
            v = f()
            return v, self.out
        finally:
            self.out = saved

    def fresh(self, ty, hint="t"):
        """A variable at function scope. Owning ones start empty and are
           freed on the way out."""
        self.n += 1
        c = f"{re.sub(r'[^A-Za-z0-9]', '_', hint)}_{self.n}"
        self.vars.append((c, self.norm(concrete(ty))))
        return c

    def holds(self, ty, v):
        """Every value of `v`'s type fits `ty`. The checker lets a binding
           with no width of its own go anywhere; C would truncate it."""
        ty, t = self.norm(ty), self.norm(v.ty)
        if not is_num(t):
            return
        if v.lits:
            ok = all(fits(x, ty) for x in v.lits)
        else:
            w = INTS[t.name]
            ok = fits((1 << w - signed(t)) - 1, ty) and \
                (not signed(t) or signed(ty) and INTS[ty.name] >= w)
        if not ok:
            self.refuse(f"a {t} where a {ty} is wanted. Write the type at "
                        f"the binding it came from")

    def own(self, dst, v, ty):
        """Give `dst`, a `ty`, its own copy of `v` — or `v` itself, if
           temporary."""
        self.holds(ty, v)
        t = self.norm(v.ty)
        if not self.owning(t):
            self.emit(f"{dst} = {v.c};")
        elif v.temp:
            c = self.ctype(t)
            if v.made and not self.owed(t):
                # What was there goes now. Left in `v`, it would last until
                # this is run again, or the function ends.
                self.emit(f"{{ {c} s = {dst}; {dst} = {v.c}; "
                          f"{v.c} = ({c}){{0}}; {c}_free(&s); }}")
            else:
                self.emit(f"{{ {c} s = {dst}; {dst} = {v.c}; {v.c} = s; }}")
        else:
            self.emit(f"{self.ctype(t)}_copy(&{dst}, &{v.c});")
        if self.owed(t):
            self.emit(f"hew_moved(&{dst}.h);")

    def fill(self, at, v):
        """All that is in the list `v` goes in the record that has `at`. It
           may be there already."""
        self.emit(f"memmove({at}, {v.c}.at, sizeof {at});")

    def impure(self, n):
        """May evaluating this write something another operand reads?"""
        return any(isinstance(x, Assign) or
                   (isinstance(x, Call) and isinstance(x.fn, Name)
                    and (x.fn.id == "make_room" or any(p.ty.name.startswith("&mut")
                            for p in getattr(self.fns.get(x.fn.id),
                                             "params", ()))))
                   for x in walk(n))

    def exprs(self, ns, lent=()):
        """Operands, left to right. C does not promise an order, so an
           operand is pinned if anything after it may write. One that is
           `lent` is a place, not a value, and must not be copied."""
        vs = []
        for i, n in enumerate(ns):
            v = self.expr(n)
            if any(self.impure(m) for m in ns[i + 1:]) \
                    and type(v.ty) is not int and not v.temp:
                if i in lent:
                    if any(isinstance(x, Index) for x in walk(n)):
                        self.refuse("an indexed place, lent before an "
                                    "argument with side effects")
                    vs.append(v)
                    continue
                if self.owning(v.ty):
                    self.refuse("an operand holding a list, evaluated before "
                                "one that may write it. Bind it first")
                t = self.fresh(v.ty)
                self.emit(f"{t} = {v.c};")
                v = Val(t, v.ty)
            vs.append(v)
        return vs

    # ── expressions
    def expr(self, n):
        self.line = getattr(n, "line", 0) or self.line
        if isinstance(n, Lit):
            if isinstance(n.value, bool):
                return Val(str(n.value).lower(), BOOL)
            if isinstance(n.value, int):
                return self.lit(n.value)
            if isinstance(n.value, float):
                w = n.value.width
                return Val(n.value.hex() + "f" * (w == 32), Prim(f"f{w}"))
            self.refuse("a string")
        if isinstance(n, Name):
            if n.id in self.env:
                v = self.env[n.id]
                return Val(v.c, v.ty, place=True, temp=v.movable
                           and id(n) in self.last and self.owning(v.ty))
            if n.id in self.tc.variant_payload:
                return self.variant(n.id, [])
            self.refuse(f"the name {n.id}")
        if isinstance(n, Un):
            if n.op == "-" and isinstance(n.e, Lit) \
                    and type(n.e.value) is int:
                return self.lit(-n.e.value)
            if n.op == "!":
                return Val(f"(!{self.expr(n.e).c})", BOOL)
            v = self.expr(n.e)
            if is_float(self.norm(v.ty)):
                return Val(f"(-{v.c})", self.norm(v.ty))
            # Which the prover saw as this, and has shown to fit.
            return self.expr(Bin("-", Lit(0, n.line), n.e, n.line))
        if isinstance(n, Bin):
            return self.binop(n)
        if isinstance(n, FieldGet):
            o = self.expr(n.obj)
            ty = dict(self.fields(self.norm(o.ty)))[n.name]
            many = self.flat(self.norm(o.ty), n.name)
            if many:
                return self.within_it(o.c, n.name, ty, many)
            # Its discharge may yet want all of it.
            dead = not self.owed(o.ty) and (
                o.temp or (id(n) in self.last and isinstance(n.obj, Name)
                           and self.env[n.obj.id].movable))
            return Val(f"{o.c}.m_{n.name}", ty, place=o.place,
                       temp=dead and self.owning(ty))
        if isinstance(n, Index):
            o, k = self.exprs([n.obj, n.key])
            if self.is_map(self.norm(o.ty)):
                return self.map_at(o, k)
            return Val(f"{o.flat[0] if o.flat else o.c + '.at'}[{k.c}]",
                       self.norm(o.ty).args[0], place=o.place)
        if isinstance(n, RecordLit):
            ty = Named(n.ty)
            # One written out here goes straight in, with no list made of it.
            here = {f for f, e in n.fields if self.flat(ty, f)
                    and isinstance(e, Call) and isinstance(e.fn, Name)
                    and e.fn.id == "__list"}
            vs = iter(self.exprs([x for f, e in n.fields
                                  for x in (e.args if f in here else [e])]))
            self.ctype(ty)
            t = self.fresh(ty)
            for f, e in n.fields:
                ft = self.tc.field_ty[(n.ty, f)]
                if f in here:
                    for i in range(len(e.args)):
                        self.own(f"{t}.m_{f}.at[{i}]", next(vs),
                                 self.norm(ft).args[0])
                elif self.flat(ty, f):
                    self.fill(f"{t}.m_{f}.at", next(vs))
                else:
                    self.own(f"{t}.m_{f}", next(vs), ft)
            if self.owed(ty):
                self.emit(f'hew_hold(&{t}.h, {self.ending(ty)}, "{n.ty}");')
            return Val(t, ty, True)
        if isinstance(n, Block):
            return self.block(n, True)
        if isinstance(n, If):
            return self.if_(n, True)
        if isinstance(n, Within):
            return self.within(n, True)
        if isinstance(n, Match):
            return self.match(n, True)
        if isinstance(n, Return):
            return self.expr(n.e)
        if isinstance(n, Assign):
            return self.assign(n)
        if isinstance(n, Call):
            return self.call(n)
        if isinstance(n, Quant):
            return self.scoped(lambda: self.quant(n))
        self.refuse(f"`{type(n).__name__.lower()}`")

    def lit(self, v):
        concrete(v)
        if v == -(1 << 63):
            return Val("INT64_MIN", v)
        c = f"{v}" if abs(v) < 1 << 31 else \
            f"{v}LL" if abs(v) < 1 << 63 else f"{v}ULL"
        return Val(f"({c})" if v < 0 else c, v)

    def wide(self, *vs):
        """A type that holds each of these exactly."""
        return "int64_t" if all(
            fits(t, Prim("i64")) if type(t) is int else t != Prim("u64")
            for t in (self.norm(v.ty) for v in vs)) else "__int128"

    def binop(self, n):
        op = n.op
        if op in ("&&", "||", "==>"):
            a = self.expr(n.l)
            b, side = self.capture(lambda: self.expr(n.r))
            l = f"(!{a.c})" if op == "==>" else a.c
            cop = "&&" if op == "&&" else "||"
            if not side:
                return Val(f"({l} {cop} {b.c})", BOOL)
            t = self.fresh(BOOL)
            self.emit(f"{t} = {l};")
            self.emit(f"if ({t if op == '&&' else '!' + t}) {{")
            self.out += side
            self.emit(f"{t} = {b.c}; }}")
            return Val(t, BOOL)
        a, b = self.exprs([n.l, n.r])
        ta, tb = self.norm(a.ty), self.norm(b.ty)
        if op in ("==", "!=") and ta == tb == BOOL:
            return Val(f"({a.c} {op} {b.c})", BOOL)
        if op in ("==", "!=") and ta == tb and self.key_fields(ta):
            return Val(("!" if op == "!=" else "") + self.same(ta, a.c, b.c),
                       BOOL)
        if op in ("<", ">", "<=", ">=") and ta == tb and self.key_fields(ta):
            x, y = (a, b) if op in ("<", ">=") else (b, a)
            return Val(("!" if "=" in op else "")
                       + self.before(ta, x.c, y.c), BOOL)
        if is_float(ta) and ta == tb:
            return Val(f"({a.c} {op} {b.c})",
                       BOOL if op in FLOAT_COMPARE else ta)
        if not (is_num(ta) and is_num(tb)):
            self.refuse(f"`{op}` on {ta} and {tb}")
        # C converts a negative operand to unsigned when the other one is.
        # hew compares and computes on integers, so where the signs differ
        # the operation is done in a type that holds both.
        lits = [t for t in (ta, tb) if type(t) is int]
        typed = [t for t in (ta, tb) if type(t) is not int]
        same = len({signed_op(t) for t in typed}) <= 1 and \
            all(any(fits(v, t) for t in typed) or not signed_op(-1)
                for v in lits)
        if op in ("==", "!=", "<", ">", "<=", ">="):
            if same and typed:
                return Val(f"({a.c} {op} {b.c})", BOOL)
            w = self.wide(a, b)
            return Val(f"(({w}){a.c} {op} ({w}){b.c})", BOOL)
        ty = join(ta, tb)
        c = self.ctype(ty)
        if op in ("&", "|", "^"):
            if not same or signed(ty):
                self.refuse(f"`{op}` on signed operands")
            return Val(f"(({c})({a.c} {op} {b.c}))", ty)
        if op in ("/", "%") and signed(ty):
            # The lowest value over -1 has no answer, which `/` owes. Its
            # remainder is nothing, but C will not say so.
            w = self.wide(a, b)
            if op == "%" and w == "int64_t" and (
                    tb == -1 if type(tb) is int else signed(tb)):
                return Val(f"(({c})hew_rem({a.c}, {b.c}))", ty)
            return Val(f"(({c})(({w}){a.c} {op} ({w}){b.c}))", ty)
        if same and typed:
            return Val(f"(({c})(({c}){a.c} {op} ({c}){b.c}))", ty)
        # The answer is known to fit `ty`, and so whatever holds that too.
        w = self.wide(a, b) if ty != Prim("u64") else "__int128"
        return Val(f"(({c})(({w}){a.c} {op} ({w}){b.c}))", ty)

    def scoped(self, f):
        env = self.env
        self.env = dict(env)
        try:
            return f()
        finally:
            self.env = env

    def block(self, n, want):
        def go():
            v = None
            for s, then in zip(n.stmts, n.stmts[1:]):
                if self.taken_out(s, then):
                    self.outs.add(id(s))
            for i, s in enumerate(n.stmts):
                if isinstance(s, Let) and isinstance(s.value, Task):
                    if s.name == s.value.names[0]:
                        self.together(n.stmts[i:i + len(s.value.names)])
                    v = None
                    continue
                v = self.stmt(s, want and i == len(n.stmts) - 1)
            if want and v is None:
                self.refuse("a block with no value where one is needed")
            return v
        return self.scoped(go)

    def taken_out(self, s, then):
        """`let was = s.cs; s.cs = e`, where `e` does not read `s`: nobody can
           see what is in `s.cs` between the two, so it is moved, not copied."""
        if not (isinstance(s, Let) and s.handler is None
                and isinstance(s.value, FieldGet) and isinstance(then, Assign)
                and same_place(then.target, s.value)) or self.holding:
            return False                # a deadline in `e` could see
        at = s.value
        while isinstance(at, FieldGet):
            at = at.obj
        return isinstance(at, Name) and at.id != s.name and not any(
            isinstance(x, Name) and x.id == at.id for x in walk(then.value))

    def if_(self, n, want):
        if want and id(n) in self.strides:
            return self.stride(*self.strides[id(n)])
        if want and id(n) in self.halves:
            return self.halve(*self.halves[id(n)])
        c = self.expr(n.cond)
        if want and n.els is None:
            self.refuse("the value of an `if` with no `else`")
        t, tside = self.capture(lambda: self.arm(n.then, want))
        e, eside = self.capture(lambda: self.arm(n.els, want)) \
            if n.els is not None else (None, [])
        dst = self.settle([(t, tside), (e, eside)]) if want else None
        self.emit(f"if ({c.c}) {{")
        if id(n) in self.steers:
            self.emit("HEW_BRANCH();")
        self.out += tside
        if n.els is not None:
            self.emit("} else {")
            self.out += eside
        self.emit("}")
        return dst

    def stride(self, base, d, step, plus, guards, test, xs, other):
        """`base + d` if the test holds, and otherwise `base`, with no branch
           on what is loaded. `other` is for the test the other way up."""
        at = self.expr(base)
        ty = concrete(self.norm(at.ty))
        dst = self.fresh(ty)
        self.emit(f"{dst} = {at.c};")
        # Two rounds on. It may be past the end, so it is never a pointer.
        on = f"(uint64_t){dst}"
        for _ in range(2):
            on = f"({on} * {step} + {plus})"
        o = self.expr(xs)
        self.emit(f"HEW_AHEAD({o.c}.at, {on});")
        for g in guards:
            c = self.expr(g)
            self.emit(f"if ({'!' if other else ''}({c.c})) {{")
        c = self.expr(test)
        self.emit(f"{dst} += ({self.ctype(ty)})({'!' if other else ''}"
                  f"({c.c})) * {d};")
        if guards:
            self.emit("}" * len(guards))
        return Val(dst, ty, True)

    def halve(self, near, half, test, look, other):
        """`near + half` if the test holds, and otherwise `near`, with no
           branch. `other` is for the test the other way up."""
        at, by = self.expr(near), self.expr(half)
        ty = concrete(self.norm(at.ty))
        dst = self.fresh(ty)
        o, k = self.expr(look.obj), self.expr(look.key)
        self.emit(f"HEW_HALVES({o.c}.at, {k.c}, {by.c});")
        c = self.expr(test)
        self.emit(f"{dst} = {at.c} + ({self.ctype(ty)})({'!' if other else ''}"
                  f"({c.c})) * {by.c};")
        self.emit(f"HEW_CHOSEN({dst});")
        return Val(dst, ty, True)

    def settle(self, arms):
        """One variable for whichever arm runs. Each arm gives it its value,
           at the end of its own statements."""
        vs = [v for v, _ in arms]
        lits = sum((v.lits for v in vs), []) if all(v.lits for v in vs) \
            else None
        if lits:
            ty = concrete(max(lits, key=abs)) if min(lits) >= 0 \
                else Prim("i64")
        else:
            typed = [v.ty for v in vs if not v.lits]
            ty = typed[0]
            if is_num(self.norm(ty)):
                for t in typed[1:]:
                    ty = join(self.norm(ty), self.norm(t))
        dst = self.fresh(ty)
        for v, side in arms:
            self.out, saved = side, self.out
            self.own(dst, v, ty)
            self.out = saved
        return Val(dst, concrete(ty), True, lits=lits)

    # ── sums
    def variant(self, name, args):
        ty = Named(self.checker.variant_owner[name])
        c = self.ctype(ty)
        vs = self.exprs(args)
        k = [vn for vn, _ in self.variants(ty)].index(name)
        t = self.fresh(ty)
        if self.boxed(ty):
            if not args:
                self.emit(f"{c}_free(&{t}); {t} = ({c})(uintptr_t){k};")
                return Val(t, ty, True)
            self.emit(f"{{ {c} n = {c}_new({k});")
            for i, (v, p) in enumerate(zip(vs, self.tc.variant_payload[name])):
                self.own(f"n->u.v{k}.m{i}", v, p)
            self.emit(f"{c}_free(&{t}); {t} = n; }}")
            return Val(t, ty, True)
        if self.owning(ty):
            self.emit(f"{c}_free(&{t}); {t} = ({c}){{0}};")
        self.emit(f"{t}.tag = {k};")
        for i, (v, p) in enumerate(zip(vs, self.tc.variant_payload[name])):
            self.own(f"{t}.u.v{k}.m{i}", v, p)
        return Val(t, ty, True)

    def match(self, n, want):
        """A binder is a value of its own. Copying is skipped where nothing
           can tell: neither it nor what it came from is written while it is
           in scope, so it is read where it lies. If what it came from is
           dead, it may be taken from there."""
        v = self.expr(n.scrut)
        ty = self.norm(v.ty)
        if not (isinstance(ty, Named) and self.types[ty.name].kind == "sum"):
            self.refuse(f"a `match` on {ty}")
        c, src = self.ctype(ty), root(n.scrut)
        self.n += 1
        m = f"m_{self.n}"
        order = [vn for vn, _ in self.variants(ty)]
        arms = []
        for vn, binds, body in n.arms:
            arms.append((vn, *self.capture(
                lambda: self.match_arm(vn, binds, body, m, order, src, want,
                                       v.temp))))
            if vn == "_":
                break
        dst = self.settle([(a, side) for _, a, side in arms]) if want else None
        if self.boxed(ty):
            self.emit(f"{{ {c} {m} = {v.c}; switch ({c}_TAG({m})) {{")
        else:
            self.emit(f"{{ {'' if v.temp else 'const '}{c} *{m} = &{v.c}; "
                      f"switch ({m}->tag) {{")
        for i, (vn, _, side) in enumerate(arms):
            # The arms are exhaustive, so the last needs no test.
            self.emit(f"case {order.index(vn)}: {{" if i < len(arms) - 1
                      else "default: {")
            self.out += side
            self.emit("break; }")
        self.emit("} }")
        return dst

    def told(self, nm, src, body):
        """Could `body` tell binder `nm` from a copy of it? Only if it writes
           one of them, and taking what `nm` came from is a write."""
        written = self.writes(body)
        return nm in written or isinstance(src, Name) and (
            src.id in written or any(
                isinstance(x, Name) and x.id == src.id and id(x) in self.last
                for x in walk(body)))

    def match_arm(self, vn, binds, body, m, order, src, want, dead):
        def go():
            for (_, nm), (i, p) in zip(binds, enumerate(
                    self.tc.variant_payload.get(vn, ()))):
                at_ = Val(f"{m}->u.v{order.index(vn)}.m{i}", strip(p),
                          dead and self.owning(p))
                if not self.owning(p) or self.told(nm, src, body):
                    self.ctype(p)
                    own = self.fresh(p, "v_" + nm)
                    self.own(own, at_, p)
                    at_ = Val(own, strip(p), True)
                self.env[nm] = Local(at_.c, at_.ty, at_.temp)
            return self.arm(body, want)
        return self.scoped(go)

    def arm(self, n, want):
        return self.block(n, want) if isinstance(n, Block) \
            else self.stmt(n, want)

    # ── statements
    def stmt(self, s, want=False):
        self.line = getattr(s, "line", 0) or self.line
        if isinstance(s, Let):
            return self.let(s)
        if isinstance(s, While):
            if want:
                self.refuse("the value of a loop")
            return self.while_(s)
        if isinstance(s, If):
            return self.if_(s, want)
        if isinstance(s, Within):
            return self.within(s, want)
        if isinstance(s, Serve):
            return self.serve(s)
        if isinstance(s, Match):
            return self.match(s, want)
        if isinstance(s, Block):
            return self.block(s, want)
        v = self.expr(s)
        return v

    def empty(self, ty):
        self.ctype(ty)
        v = Val(self.fresh(ty), ty, True)
        if self.is_map(self.norm(ty)):
            self.map_empty(v)
        else:
            self.emit(f"{v.c}.len = 0;")
        return v

    def hold(self, s):
        """What is kept has memory of its own, which goes when this function
           returns. It is made by a call that can be made again, so what that
           is given is kept as well."""
        self.deep = True
        self.passes += 2
        call = s.value.call
        fn = self.fns[call.fn.id]
        cname, args, ret = self.passing(fn, call, False)
        self.asks += 1
        k = f"hew_hold{self.asks}"
        params, c = self.tc.fn_sig[fn.name][0], self.ctype(ret)
        fields, sets = "", []
        for j, (a, p) in enumerate(zip(args, params)):
            byref = self.owning(p)
            v = self.fresh(strip(p), "kept")
            self.own(v, Val(f"(*{a})" if byref else a, strip(p)), strip(p))
            fields += f" {'const ' if byref else ''}{self.ctype(p)} " \
                      f"{'*' if byref else ''}a{j};"
            sets.append(f".a{j} = {'&' if byref else ''}{v}")
        self.fn_c.append(
            f"struct {k} {{ struct hew_stand s; {c} v;{fields} }};\n"
            f"static void {k}_run(void *v) {{\n    struct {k} *t = v;\n"
            f"    t->v = {cname}("
            + ", ".join(f"t->a{j}" for j in range(len(params))) + ");\n"
            + "    hew_newest(&t->v.h);\n" * self.owed(ret) + "}")
        t = f"{k}_{self.n}"
        self.n += 1
        self.stands.append(t)
        self.standing_vars.append(f"    struct {k} {t} = {{0}};")
        self.emit(f"{t} = (struct {k}){{ {', '.join(sets) or '0'} }};")
        self.emit(f"hew_hold_up(&{t}.s, {k}_run, &{t}, &{t}.v);")
        ty = App("held", (self.norm(ret),))
        h = self.fresh(ty, "v_" + s.name)
        self.emit(f"{h} = &{t}.s;")
        self.env[s.name] = Local(h, ty, True)

    def ask(self, fn, cname, args, ret, held, out=None):
        """A call, lent what is held: with that one's memory, and one at a
           time. An answer that has memory is copied before the next."""
        self.deep = True
        self.passes += 2
        self.asks += 1
        k = f"hew_ask{self.asks}"
        i, at = held
        params, c, keeps = self.tc.fn_sig[fn.name][0], self.ctype(ret), \
            self.owning(ret)
        kc = self.ctype(params[i])
        byref = params[i].mut or self.owning(params[i])
        fields, sets, give = "", [], []
        for j, (a, p) in enumerate(zip(args, params)):
            if j == i:
                give.append(f"{'' if byref else '*'}({kc} *)t->s->v")
                continue
            ptr = self.owning(p)
            fields += f" {'const ' if ptr else ''}{self.ctype(p)} " \
                      f"{'*' if ptr else ''}a{j};"
            sets.append(f".a{j} = {a}")
            give.append(f"t->a{j}")
        out = out or self.fresh(ret)
        self.fn_c.append(
            f"struct {k} {{ struct hew_stand *s; {c} r, *to;{fields} }};\n"
            f"static void {k}_run(void *v) {{\n    struct {k} *t = v;\n"
            + "    HEW_DID();\n" * (params[i].mut
                                    or bool(set(fn.uses) - {"clock.deadline"}))
            + f"    t->r = {cname}({', '.join(give)});\n}}" + (
                f"\nstatic void {k}_take(void *v) {{ struct {k} *t = v; "
                f"{c}_copy(t->to, &t->r); }}\n"
                f"static void {k}_drop(void *v) {{ struct {k} *t = v; "
                f"{c}_free(&t->r); }}" if keeps else ""))
        t = f"ask{self.asks}_{self.n}"
        self.emit(f"struct {k} {t} = {{ {', '.join(['.s = ' + at, f'.to = &{out}', *sets])} }};")
        self.emit(f"hew_ask_of({at}, {k}_run, {k + '_take' if keeps else 0}, "
                  f"{k + '_drop' if keeps else 0}, &{t});")
        if not keeps:
            self.emit(f"{out} = {t}.r;")
        return Val(out, ret, True)

    def let(self, s):
        if isinstance(s.value, Hold):
            return self.hold(s)
        if s.handler is not None:
            self.refuse("an error handler")
        if s.ty is not None:
            ty = resolve(s.ty, self.types, "", [])
        if isinstance(s.value, Call) and s.ty is not None \
                and isinstance(s.value.fn, Name) \
                and s.value.fn.id == "__list" and not s.value.args:
            v = self.empty(ty)
        else:
            v = self.expr(s.value)
            if id(s) in self.outs and not v.flat:
                v = Val(v.c, v.ty, True)
        if s.ty is not None:
            pass
        elif type(v.ty) is int:
            ty = self.local_type(s, v.ty)
        else:
            ty = strip(v.ty)
        self.ctype(ty)
        c = self.fresh(ty, "v_" + s.name)
        self.own(c, v, ty)
        local = self.env[s.name] = Local(c, ty, True)
        local.let = s
        return Val(c, ty)

    def task(self, fn, call, v):
        """`v`, a call that runs with memory of its own. It writes nothing of
           whoever makes it, so what it is given goes by address."""
        self.deep = True
        self.passes += 2                 # it may run on this very stack
        cname, args, ret = self.passing(fn, call, False)
        k = f"hew_task{len(self.tasks)}"
        self.tasks.append(k)
        params, keeps = self.tc.fn_sig[fn.name][0], self.owning(ret)
        fields, held = "", self.lent_held
        for j, p in enumerate(params):
            if held and j == held[0]:
                fields += f" hew_standing a{j};"
                args[j] = held[1]
            else:
                fields += f" {'const ' if self.owning(p) else ''}" \
                          f"{self.ctype(p)} {'*' if self.owning(p) else ''}a{j};"
        given = [f"t->a{j}" for j in range(len(params))]
        if held:
            _, does = self.capture(lambda: self.ask(
                fn, cname, given, ret, (held[0], given[held[0]]), "t->r"))
        else:
            does = [f"t->r = {cname}({', '.join(given)});"]
        self.fn_c.append(
            f"struct {k} {{{fields} {self.ctype(ret)} r; }};\n"
            f"static void {k}_run(void *v) {{\n    struct {k} *t = v;\n"
            + "".join(f"    {x}\n" for x in does) + "}")
        self.emit(f"struct {k} {v} = {{0}};")
        for j, a in enumerate(args):
            self.emit(f"{v}.a{j} = {a};")
        return ret, f"{{ .f = {k}_run, .a = &{v}, .keeps = {int(keeps)} }}"

    def instead(self, c, els, ret):
        """What an `else` gives, where a task gave nothing."""
        last = els.stmts[-1:]
        if last and isinstance(last[0], Call) and not last[0].args \
                and isinstance(last[0].fn, Name) \
                and last[0].fn.id == "__list":
            self.block(Block(els.stmts[:-1]), False)
            self.own(c, self.empty(ret), ret)
        else:
            self.own(c, self.block(els, True), ret)

    def within(self, n, want):
        """A call with a time of its own. It is cut off wherever it is, so it
           has its own memory and writes nothing of ours: a value that was
           half way through being changed is one that nobody may see."""
        calls = n.body.stmts
        fn = self.fns.get(calls[0].fn.id) if len(calls) == 1 \
            and isinstance(calls[0], Call) \
            and isinstance(calls[0].fn, Name) else None
        if fn is None:
            self.refuse("a `within` of more than one call of a function. Make "
                        "what is in it a function")
        call, (params, ret) = calls[0], self.tc.fn_sig[fn.name]
        if any(isinstance(x, Call) for a in call.args for x in walk(a)):
            self.refuse(f"a call among what {fn.name} is given in a `within`: "
                        f"that is part of what it has the time for. Make it "
                        f"part of a function")
        for p, a in zip(params, call.args):
            if isinstance(p, Ref) and p.mut and not (
                    isinstance(a, Name) and a.id in self.env
                    and holds(self.norm(self.env[a.id].ty))):
                self.refuse(f"a `within` that lends {fn.name} what it may "
                            f"write: it would be left half written. Return it")
        if any(self.tc.linear_reachable(t) for t in (*params, ret)
               if not isinstance(t, Ref)):
            self.refuse(f"a `within` whose {fn.name} takes or gives something "
                        f"that has to be discharged")
        ms = self.expr(n.ms)
        v = f"task{self.n}"
        self.n += 1
        ret, init = self.task(fn, call, v)
        dst = self.fresh(ret) if want else None
        self.emit(f"struct hew_call {v}_call = {init};")
        self.emit(f"if (hew_within(&{v}_call, {ms.c})) {{")
        if want:
            self.own(dst, Val(f"{v}.r", ret), ret)
        if self.owning(ret):
            self.emit(f"hew_let_go(&{v}_call);")
        self.emit("} else {")
        if want:
            self.instead(dst, n.els, ret)
        else:
            self.block(n.els, False)
        self.emit("}")
        return Val(dst, ret, True) if want else None

    def serve(self, n):
        """What they are given is worked out once, before the door opens, and
           goes by address: this waits, so nobody writes it meanwhile."""
        self.deep = True
        self.passes += 2
        port, runs, ts = self.expr(n.port), [], self.n
        self.n += 1
        for i, part in enumerate((n.body, n.els)):
            call = part.stmts[0]
            fn = self.fns[call.fn.id]
            params, ret = self.tc.fn_sig[fn.name]
            at = next(j for j, a in enumerate(call.args)
                      if isinstance(a, Name) and a.id == "it")
            who = self.norm(params[at])
            outer = self.env
            self.env = {**outer, "it": Local("it", who)}
            cname, args, ret = self.passing(fn, call, False)
            self.env = outer
            k = f"hew_task{len(self.tasks)}"
            self.tasks.append(k)
            fields = "".join(
                f" {'const ' if self.owning(p) else ''}{self.ctype(p)} "
                f"{'*' if self.owning(p) else ''}a{j};"
                for j, p in enumerate(params) if j != at)
            does = f"{cname}(" + ", ".join(
                "&it" if j == at else f"t->a{j}"
                for j in range(len(params))) + ");"
            if self.owning(ret):
                does = f"{self.ctype(ret)} r = {does} {self.ctype(ret)}_free(&r);"
            self.fn_c.append(
                f"struct {k} {{{fields} char none; }};\n"
                f"static void {k}_run(void *v) {{\n    struct {k} *t = v;\n"
                f"    (void)t;\n    {self.ctype(who)} it = "
                f"{{ .m_id = hew_visit }};\n    {does}\n}}")
            v = f"serve{ts}_{i}"
            self.emit(f"struct {k} {v} = {{0}};")
            for j, a in enumerate(args):
                if j != at:
                    self.emit(f"{v}.a{j} = {a};")
            runs += [f"{k}_run", f"&{v}"]
        self.serves += 1
        self.emit(f"hew_serve({port.c}, {', '.join(runs)});")

    def together(self, lets):
        """All that they are given, then all of them at once, then their
           answers in turn. Lists go by address: nobody writes until they
           have ended. An answer is copied, as its memory was the task's."""
        begun, ts = [], self.n
        self.n += 1
        for i, s in enumerate(lets):
            call = s.value.call
            fn = self.fns[call.fn.id]
            far = {u for u in fn.uses if u.split(".")[0].split("@")[0]
                   not in ("clock", "file", "held", "io", "net")
                   or u.split("@")[0] == "net.serve"}
            if far:
                self.refuse(f"{fn.name} as a task: it uses {sorted(far)}, "
                            f"which only one thread may")
            v = f"task{ts}_{i}"
            ret, init = self.task(fn, call, v)
            begun.append((s, v, ret, init))
        cs = f"calls{ts}"
        self.emit(f"struct hew_call {cs}[] = {{ "
                  + ", ".join(b[3] for b in begun) + " };")
        self.emit(f"hew_together({cs}, {len(begun)});")
        for i, (s, v, ret, _) in enumerate(begun):
            c = self.fresh(ret, "v_" + s.name)
            def answer():
                self.own(c, Val(f"{v}.r", ret), ret)
                if self.owning(ret):
                    self.emit(f"hew_let_go(&{cs}[{i}]);")
            if s.value.els is None:
                self.emit(f"if ({cs}[{i}].why) hew_die({cs}[{i}].why);")
                answer()
            else:
                self.emit(f"if ({cs}[{i}].why) {{")
                self.instead(c, s.value.els, ret)
                self.emit("} else {")
                answer()
                self.emit("}")
            self.env[s.name] = Local(c, ret, True)

    # `let i = 0` gives `i` no width of its own. It takes the width of
    # what is later assigned to it, found by compiling the function again
    # until no assignment widens anything.
    def local_type(self, s, lit):
        ty = self.lets.setdefault(id(s), concrete(lit))
        if not fits(lit, ty):
            self.refuse(f"{s.name!r}, which starts at {lit} and is assigned "
                        f"{ty}. Write its type at the binding")
        return ty

    def widen(self, local, ty):
        s = getattr(local, "let", None)
        ty = self.norm(ty)
        if s is None or id(s) not in self.lets or type(ty) is int:
            if type(ty) is int and is_num(self.norm(local.ty)) \
                    and not fits(ty, self.norm(local.ty)):
                self.refuse(f"assigning {ty} to a {local.ty}. Write the "
                            f"type at the binding")
            return
        was = self.lets[id(s)]
        if signed(was) != signed(ty):
            self.refuse(f"{s.name!r}, which holds both {was} and {ty}. "
                        f"Write its type at the binding")
        if INTS[ty.name] > INTS[was.name]:
            self.lets[id(s)] = ty
            self.again = True

    def one_store(self, n):
        """A loop that appends the low bytes of a number, lowest first: all of
           them at once, where the list has room for eight already. The loop
           is still there, for when it has not, and finds nothing to do."""
        def name(x):
            v = self.env.get(x.id) if isinstance(x, Name) else None
            t = self.norm(v.ty) if v else None
            return x.id if t and is_num(t) and not signed(t) else None

        def less(x, op, v):
            """The name, in `name op v`."""
            return name(x.l) if isinstance(x, Bin) and x.op == op and \
                isinstance(x.r, Lit) and x.r.value == v else None

        left = less(n.cond, ">", 0)
        if left is None or not isinstance(n.body, Block) \
                or len(n.body.stmts) != 3 \
                or not all(isinstance(x, Assign) for x in n.body.stmts):
            return
        put, *rest = n.body.stmts
        did = {name(x.target): x.value for x in rest}
        rest = [x for x in did if x not in (left, None)]
        if len(rest) != 1 or left not in did or \
                less(did[left], "-", 1) != left or \
                less(did[rest[0]], "/", 256) != rest[0]:
            return
        v, xs = put.value, put.target
        if not (isinstance(v, Call) and isinstance(v.fn, Name)
                and v.fn.id == "append" and same_place(xs, v.args[0])):
            return
        while isinstance(xs, FieldGet):
            xs = xs.obj
        e = v.args[1]
        if isinstance(e, RecordLit) and len(e.fields) == 1:
            e = e.fields[0][1]
        if isinstance(e, Call) and isinstance(e.fn, Name) \
                and e.fn.id in self.types and len(e.args) == 1:
            e = e.args[0]
        if not isinstance(xs, Name) or less(e, "%", 256) != rest[0]:
            return
        to = self.expr(put.target)
        if not self.one_byte(self.norm(to.ty).args[0]):
            return
        i, x = self.env[left].c, self.env[rest[0]].c
        self.emit(f"if ({i} <= 8 && {to.c}.cap - {to.c}.len >= 8) {{")
        self.emit(f"hew_put64({to.c}.at + {to.c}.len, {x}); "
                  f"{to.c}.len += {i};")
        self.emit(f"{x} = {i} == 8 ? 0 : (uint64_t){x} >> 8 * {i}; "
                  f"{i} = 0; }}")

    def one_byte(self, t):
        """Is it a byte, or a record of one and no more?"""
        t = self.norm(t)
        d = self.types.get(t.name) if isinstance(t, Named) else None
        fs = self.fields(t) if d is not None and not d.linear \
            and d.kind == "record" else ()
        return (fs[0][1] if len(fs) == 1 else t) == Prim("u8")

    def quant(self, n):
        """`all` and `any` as a condition of the program's own: a loop that
           stops at the first element to settle it."""
        if n.kind not in ("all", "any") or n.over_type:
            self.refuse(f"`{n.kind}` over this")
        # It is asked again for each element, so nothing in it is read last.
        last, self.last = self.last, set()
        try:
            if isinstance(n.src, Range):
                lo, hi = self.exprs([n.src.lo, n.src.hi])
                ts = {str(self.norm(v.ty)): self.norm(v.ty)
                      for v in (lo, hi) if v.lits is None}
                if len(ts) != 1:
                    self.refuse("a range whose ends are not of one type")
                ty, = ts.values()
                i, top = self.fresh(ty, n.var), self.fresh(ty, "top")
                self.own(top, hi, ty)
                self.own(i, lo, ty)
                self.env[n.var] = Local(i, ty)
            else:
                o = self.expr(n.src)
                ty = self.norm(o.ty)
                if o.flat or not (isinstance(ty, App) and ty.name == "list"):
                    self.refuse(f"`{n.kind}` over what is not a list")
                if not o.place or o.temp:
                    xs = self.fresh(o.ty)
                    self.own(xs, o, o.ty)
                    o = Val(xs, o.ty, place=True)
                i, top = self.fresh(Prim("u32"), n.var), f"{o.c}.len"
                self.emit(f"{i} = 0;")
                self.env[n.var] = Local(f"{o.c}.at[{i}]", strip(ty.args[0]))
            out = self.fresh(Prim("bool"))
            self.emit(f"{out} = {'true' if n.kind == 'all' else 'false'};")
            poll = "" if self.quiet else "HEW_SAFEPOINT(); "
            self.emit(f"for (; {i} < {top}; {i}++) {{ {poll}")
            p = self.expr(n.pred)
            self.emit(f"if ({'!' if n.kind == 'all' else ''}({p.c})) "
                      f"{{ {out} = !{out}; break; }} }}")
            return Val(out, Prim("bool"))
        finally:
            self.last = last

    def while_(self, n):
        self.one_store(n)
        c, side = self.capture(lambda: self.expr(n.cond))
        poll = "" if self.quiet else "HEW_SAFEPOINT(); "
        self.emit(poll)
        if side:
            self.emit("for (;;) {")
            self.out += side
            self.emit(f"if (!{c.c}) break;")
        else:
            self.emit(f"while ({c.c}) {{")
        born, start = len(self.vars), len(self.out)
        self.block(n.body, False)
        mine = [(c, t) for c, t in self.vars[born:] if self.owning(t)]
        if any(self.boxed(t) or any(map(self.boxed, self.inside(t)))
               for _, t in mine) and self.keeps_nothing(n.body):
            self.out.insert(start, "HEW_PASS")
            self.emit("HEW_PASSED(" + " ".join(
                f"{c} = ({self.ctype(t)}){{0}};" for c, t in mine) + ")")
            self.passes += 1
        self.emit(poll + "}")

    def keeps_nothing(self, body):
        """Does all that `body` allocates die with it? It does if no name from
           outside that holds any memory is written, lent or taken here. Only
           asked where there are trees: a list keeps its room between passes,
           and that is quicker."""
        out = {x for x, v in self.env.items() if self.owning(v.ty)}
        if out & self.writes(body):
            return False
        return not any(id(x) in self.last and isinstance(root(x), Name)
                       and root(x).id in out for x in walk(body))

    def assign(self, n):
        t = n.target
        grow = self.append_in_place(n) or self.map_in_place(n)
        if grow is not None:
            return grow
        if self.impure(t):
            self.refuse("an assignment whose target has side effects")
        v = self.expr(n.value)
        dst = self.expr(t)
        if dst.flat:
            self.fill(dst.flat[0], v)
            return Val(dst.c, dst.ty)
        if isinstance(t, Name):
            self.widen(self.env[t.id], v.ty)
        if self.owning(v.ty) and not v.temp:
            # The source may be part of what is overwritten.
            tmp = self.fresh(v.ty)
            self.own(tmp, v, v.ty)
            v = Val(tmp, v.ty, True)
        self.own(dst.c, v, dst.ty if not isinstance(t, Name)
                 else self.lets.get(id(getattr(self.env[t.id], "let", None)),
                                    dst.ty))
        return Val(dst.c, dst.ty)

    def append_in_place(self, n):
        """`xs = append(xs, e)`: the old list is dead, so it is reused. So is
           that of `append(append(xs, a), b)`."""
        v, es = n.value, []
        while isinstance(v, Call) and isinstance(v.fn, Name) \
                and v.fn.id == "append":
            es.insert(0, v.args[1])
            v = v.args[0]
        if not es or not same_place(n.target, v):
            return None
        if any(self.impure(e) for e in es):
            if len(es) > 1:
                return None
            self.refuse("an `append` whose element has side effects")
        if len(es) == 1:
            vs = [self.expr(es[0])]
            dst = self.expr(n.target)
        else:
            dst = self.expr(n.target)
            # Each is of the list as it was, so all come before any goes in.
            ty, vs = self.norm(dst.ty).args[0], []
            for e in es:
                e = self.expr(e)
                if not (e.temp and self.owning(e.ty)):
                    t = self.fresh(ty)
                    self.own(t, e, ty)
                    e = Val(t, ty, True)
                vs.append(e)
        for e in vs:
            self.push(dst, e)
        return dst

    # ── maps: what core/ is asked, and what is made of its answers
    def core_call(self, m, name, *args):
        """A call of the code a map runs on, as C. Each argument is something
           C can take the address of, wherever that is wanted."""
        fn = self.fns[name + self.ends[self.norm(m.ty)]]
        params, ret = self.tc.fn_sig[fn.name]
        given = frozenset(i for i in self.takes(fn)
                          if isinstance(args[i], Val) and args[i].temp)
        cname = self.function(fn, given)
        self.callees.add(cname)
        self.asks_for_memory()
        args = [a.c if isinstance(a, Val) else a for a in args]
        call = f"{cname}(" + ", ".join(
            f"&{a}" if isinstance(p, Ref) and p.mut or self.lends(p) else a
            for a, p in zip(args, params)) + ")"
        if self.norm(ret) == BOOL or is_num(self.norm(ret)):
            return call
        t = self.fresh(ret)
        self.emit(f"{self.ctype(ret)}_free(&{t}); {t} = {call};"
                  if self.owning(ret) else f"{t} = {call};")
        return t

    def held_in(self, m):
        """The parts of a map, in the order its code takes them."""
        return [f"{m.c}.m_{f}" for f in (
            ("es", "hs", "mode", "n") if self.norm(m.ty).name == "map" else
            ("dir", "nd", "pool"))]

    def key_fields(self, t):
        return key_fields(t, self.types)

    def same(self, t, a, b):
        """Whether two of a type that can be a key are equal, as C."""
        if is_num(t):
            return f"({a} == {b})"
        return self.record_fn(t, "same", "bool", f"{self.ctype(t)} a, "
                              f"{self.ctype(t)} b", "return " + " && ".join(
                                  f"a.m_{f} == b.m_{f}"
                                  for f, _ in self.key_fields(t)) + ";") \
            + f"({a}, {b})"

    def before(self, t, a, b):
        """Whether one of these records is less than another, as C."""
        *most, last = [f for f, _ in self.key_fields(t)]
        return self.record_fn(
            t, "before", "bool", f"{self.ctype(t)} a, {self.ctype(t)} b",
            "".join(f"if (a.m_{f} != b.m_{f}) return a.m_{f} < b.m_{f}; "
                    for f in most) + f"return a.m_{last} < b.m_{last};") \
            + f"({a}, {b})"

    def scatter(self, seed, k, mask):
        """`scatter`, of either sort of key. hewrun.py has the same."""
        t = self.norm(k.ty)
        if is_num(t):
            return f"hew_scatter({seed}, {k.c}, {mask})"
        body = "uint64_t h = 0; " + " ".join(
            f"h = hew_stir(seed, h, (uint64_t){'(int64_t)' * signed(ty)}"
            f"a.m_{f});" for f, ty in sorted(self.key_fields(t),
                                             key=lambda x: x[0]))
        return self.record_fn(
            t, "scatter", "uint32_t", f"uint64_t seed, {self.ctype(t)} a, "
            "uint32_t mask", body + " return (uint32_t)h & mask;") \
            + f"({seed}, {k.c}, {mask})"

    def record_fn(self, t, what, ret, params, body):
        name = f"{self.ctype(t)}_{what}"
        if name not in self.shown:
            self.shown.add(name)
            self.struct_c.append(
                f"static inline {ret} {name}({params}) {{ {body} }}")
        return name

    def no_key(self, m):
        """A key for what core/ says of any key, and never reads."""
        K = self.norm(m.ty).args[0]
        return "0" if is_num(K) else f"({self.ctype(K)}){{0}}"

    def key_in(self, m, k):
        """A key as core/ has it. Worked out once, and before anything else
           is done to the map."""
        want = self.norm(m.ty).args[0]
        if not is_num(want):
            t = self.fresh(want)
            self.emit(f"{t} = {k.c};")
            return t
        self.holds(want, k)
        own = id_of(want, self.types)
        t, c = self.fresh(own), self.ctype(own)
        self.emit(f"{t} = ({c})({k.c}) ^ {self.top_bit(want)};"
                  if signed(want) else f"{t} = {k.c};")
        return t

    def top_bit(self, key):
        """That of what a signed key is in core/."""
        return "INT64_MIN" if id_of(key, self.types) == Prim("u64") \
            else "0x80000000u"

    def key_out(self, m, c):
        want = self.norm(m.ty).args[0]
        if not is_num(want):
            return c
        turn = f" ^ {self.top_bit(want)}" if signed(want) else ""
        return f"(({self.ctype(want)})({c}{turn}))"

    def nothing_at_all(self, m):
        """A value for what core/ says of any value, and never reads."""
        v = self.norm(m.ty).args[1]
        return self.fresh(v) if self.owning(v) else \
            f"({self.ctype(v)}){{0}}"

    def die_if(self, cond, why):
        self.emit(f'if (__builtin_expect({cond}, 0)) hew_die("{why}");')

    def map_empty(self, m):
        z = self.nothing_at_all(m)
        t = self.core_call(m, "nothing", z, self.no_key(m), z)
        c = self.ctype(m.ty)
        self.emit(f"{c}_free(&{m.c}); {m.c} = {t}; {t} = ({c}){{0}};")

    def find(self, m, k):
        """Whether a map has a key, and where its value is."""
        ty, seen = self.norm(m.ty), (m.c, k.c)
        c = self.look(m, self.key_in(m, k))
        if ty.name == "map":
            t = self.fresh(U32)
            self.emit(f"{t} = {c};")
        else:
            t = c
        self.found[seen] = t
        self.spots.add(t)
        return self.spot(m, t)

    def look(self, m, k):
        return self.core_call(
            m, "find" if self.norm(m.ty).name == "map" else "place",
            *self.held_in(m), k)

    def spot(self, m, t):
        """Of where `look` said: whether it is there, and its value's place."""
        if self.norm(m.ty).name == "map":
            return f"({t} != 0)", f"{m.c}.m_vs.at[{t}].m_v"
        return f"{t}.m_found", (f"{m.c}.m_pool.at[{m.c}.m_dir.at[{t}.m_d].m_b]"
                                f".m_at.at[{t}.m_i].m_v")

    def map_at(self, m, k):
        """The value of a key that is held. A program has mostly just asked
           `has`, so where that found it is looked at first. The key is there
           if a place in use has it, which is all that looking would say: so
           what has been done to the map since need not be followed."""
        ty, t = self.norm(m.ty), self.found.get((m.c, k.c))
        if t is None:
            return Val(self.find(m, k)[1], ty.args[1], place=m.place)
        want = self.key_in(m, k)
        K = id_of(ty.args[0], self.types)
        if ty.name == "map":
            there = (f"{t} != 0 && {t} <= {m.c}.m_n && "
                     + self.same(K, f"{m.c}.m_es.at[{t}].m_key", want))
        else:
            d = f"{m.c}.m_dir.at[{t}.m_d]"
            there = (f"{t}.m_found && {t}.m_d < {m.c}.m_nd && "
                     f"{t}.m_i < {d}.m_n && "
                     + self.same(K, f"{m.c}.m_pool.at[{d}.m_b].m_at"
                                    f".at[{t}.m_i].m_k", want))
        self.emit(f"if (__builtin_expect(!({there}), 0)) {{")
        self.emit(f"{t} = {self.look(m, want)}; }}")
        return Val(self.spot(m, t)[1], ty.args[1], place=m.place)

    def map_change(self, m, name, k, v=None):
        """`keep` or `forget`, in the map itself."""
        ty = self.norm(m.ty)
        z = self.nothing_at_all(m)
        code = "set_key" if name == "keep" else "lose_key"
        more = [k] if v is None else [k, v]
        if ty.name == "map":
            es, hs, mode, n = self.held_in(m)
            if v is not None:
                more.append("hew_seed()")
            self.emit(f"{n} = " + self.core_call(
                m, code, es, hs, f"{m.c}.m_vs", mode, n, *more,
                self.no_key(m), z) + ";")
            return
        d, nd, pool = self.held_in(m)
        if v is not None:
            # As many blocks as a u32 counts is eight terabytes, and nothing
            # proves that it takes more keys than there can be.
            self.die_if(f"{pool}.len >= 4294967294u || {d}.len >= 4294967294u",
                        "out of memory")
        t = self.core_call(m, code, d, nd, f"{m.c}.m_n", pool, *more,
                           self.no_key(m), z)
        self.emit(f"{nd} = {t}.m_nd; {m.c}.m_n = {t}.m_n;")

    def kept(self, m, v):
        """A value about to go into a map, which may be where it is now."""
        ty = self.norm(m.ty).args[1]
        t = self.fresh(ty)
        self.own(t, v, ty)
        return Val(t, ty, self.owning(ty))

    def map_in_place(self, n):
        """`m = keep(m, k, v)`: the old map is dead, so it is changed."""
        v = n.value
        if not (isinstance(v, Call) and isinstance(v.fn, Name)
                and v.fn.id in ("keep", "forget")
                and same_place(n.target, v.args[0])) \
                or any(map(self.impure, v.args[1:])):
            return None
        dst = self.expr(n.target)
        k, *rest = self.exprs(v.args[1:])
        k = self.key_in(dst, k)
        self.map_change(dst, v.fn.id, k, *(self.kept(dst, x) for x in rest))
        return dst

    def map_op(self, name, vs):
        m, *rest = vs
        ty = self.norm(m.ty)
        K = ty.args[0]
        if name == "has":
            return Val(self.find(m, rest[0])[0], BOOL)
        if name in ("keep", "forget"):
            k = self.key_in(m, rest[0])
            rest = [self.kept(m, x) for x in rest[1:]]
            t = self.fresh(ty)
            self.own(t, m, ty)
            t = Val(t, ty, True)
            self.map_change(t, name, k, *rest)
            return t
        if name == "keys":
            return self.map_keys(m)
        parts = self.held_in(m)
        if name in ("lowest", "highest"):
            # That a count over none means a first block with something in it
            # is a sum over them all, and nothing proves that either.
            self.die_if(f"!{parts[0]}.at[0].m_n", "a map has lost count")
            code = "least_key" if name == "lowest" else "most_key"
            c = self.core_call(m, code, *parts, self.no_key(m))
        else:
            k = self.key_in(m, rest[0])
            code = "next_key" if name == "key_above" else "prev_key"
            t = self.core_call(m, code, *parts, k, self.no_key(m))
            self.die_if(f"!{t}.m_there", "a map has lost a key")
            c = f"{t}.m_k"
        t = self.fresh(K)
        self.emit(f"{t} = {self.key_out(m, c)};")
        return Val(t, K)

    def map_keys(self, m):
        ty = self.norm(m.ty)
        parts = self.held_in(m)
        if ty.name == "map":
            parts = [parts[0], parts[3]]
        else:
            self.die_if(f"{parts[1]} > 33554431u", "out of memory")
        if not self.quiet:
            self.emit("HEW_SAFEPOINT();")
        ks = self.core_call(m, "all_keys", *parts, self.no_key(m))
        lst = App("list", (ty.args[0],))
        c, t = self.ctype(lst), self.fresh(lst)
        self.emit(f"{c}_room(&{t}, {ks}.len); {t}.len = {ks}.len;")
        self.emit(f"for (uint32_t i = 0; i < {ks}.len; i++) {t}.at[i] = "
                  + self.key_out(m, f"{ks}.at[i].m_k") + ";")
        return Val(t, lst, True)

    def show_map(self, c, t):
        """As the interpreter has it: each key and its value, in the order
           `keys` gives them."""
        name = self.ctype(t) + "_shown"
        if name not in self.shown:
            self.shown.add(name)
            K, V = t.args
            key = f"(({self.ctype(K)})(%s ^ {self.top_bit(K)}))" \
                if is_num(K) and signed(K) else "%s"
            each = "bool more = false; "
            if t.name == "map":
                each += "for (uint32_t i = 1; i <= a->m_n; i++) {{ {} }}"
                k, v = "a->m_es.at[i].m_key", "a->m_vs.at[i].m_v"
            else:
                each += ("for (uint32_t d = 0; d < a->m_nd; d++) "
                         "for (uint32_t i = 0; i < a->m_dir.at[d].m_n; i++) "
                         "{{ {} }}")
                item = "a->m_pool.at[a->m_dir.at[d].m_b].m_at.at[i]"
                k, v = f"{item}.m_k", f"{item}.m_v"
            one = 'if (more) printf(", "); more = true; ' \
                + self.show(key % k, K) + ' printf(": "); ' + self.show(v, V)
            self.struct_c.append(
                f"static void {name}(const {self.ctype(t)} *a) {{ "
                f'printf("{{"); {each.format(one)} printf("}}"); }}')
        return f"{name}(&{c});"

    def push(self, dst, e):
        ty = self.norm(dst.ty)
        c = self.ctype(ty)
        if not e.temp and type(e.ty) is not int:
            # The element may live in the buffer about to move.
            tmp = self.fresh(e.ty)
            self.own(tmp, e, e.ty)
            e = Val(tmp, e.ty, True)
        self.emit(f"{c}_room(&{dst.c}, {dst.c}.len + 1);")
        self.own(f"{dst.c}.at[{dst.c}.len]", e, ty.args[0])
        self.emit(f"{dst.c}.len++;")

    # ── calls
    def call(self, n):
        if not isinstance(n.fn, Name):
            self.refuse("an effect operation")
        name = n.fn.id
        if name == "__list":
            if not n.args:
                self.refuse("an empty list literal here")
            vs = self.exprs(n.args)
            et = self.norm(vs[0].ty)
            for v in vs[1:]:
                if is_num(et):
                    et = join(et, self.norm(v.ty))
            ty = App("list", (concrete(et),))
            c = self.ctype(ty)
            t = self.fresh(ty)
            self.emit(f"{c}_room(&{t}, {len(vs)});")
            for i, v in enumerate(vs):
                self.own(f"{t}.at[{i}]", v, ty.args[0])
            self.emit(f"{t}.len = {len(vs)};")
            return Val(t, ty, True)
        if name in self.fns:
            return self.call_fn(self.fns[name], n)
        if name in self.tc.variant_payload:
            return self.variant(name, n.args)
        vs = self.exprs(n.args)
        if name in MAP_OPS:
            return self.map_op(name, vs)
        if name in ("f32_from_bits", "f64_from_bits"):
            return Val(f"hew_{name[:3]}_of({vs[0].c})", Prim(name[:3]))
        if name in FLOAT_OPS:
            t = self.norm(vs[0].ty)
            if name in FLOATS:
                return Val(f"(({self.ctype(Prim(name))}){vs[0].c})",
                           Prim(name))
            if name == "sqrt":
                return Val(f"__builtin_sqrt{'f' * (t.name == 'f32')}"
                           f"({vs[0].c})", t)
            if name == "to_bits":
                return Val(f"hew_{t.name}_bits({vs[0].c})",
                           Prim("u" + t.name[1:]))
            return Val(f"hew_float_{name}({vs[0].c})", Prim(name))
        if name in ("len", "empty") and self.is_map(self.norm(vs[0].ty)):
            c = f"{vs[0].c}.m_n"
            return Val(c, U32) if name == "len" else Val(f"({c} == 0)", BOOL)
        if name in self.types:              # a refinement, already proved
            # So is that the value fits, which makes this the one place a
            # number may be narrowed.
            if not is_num(self.norm(vs[0].ty)):
                return Val(vs[0].c, Named(name), vs[0].temp)
            return Val(f"(({self.ctype(Named(name))}){vs[0].c})", Named(name))
        if name == "len" and isinstance(self.norm(vs[0].ty), App):
            return Val(f"((uint32_t){vs[0].flat[1]})" if vs[0].flat
                       else f"{vs[0].c}.len", U32)
        if name == "empty" and isinstance(self.norm(vs[0].ty), App):
            return Val(f"({vs[0].c}.len == 0)", BOOL)
        if name == "append":
            t = self.fresh(vs[0].ty)
            self.own(t, vs[0], vs[0].ty)
            dst = Val(t, vs[0].ty, True)
            self.push(dst, vs[1])
            return dst
        if name == "make_room":
            c, t = self.ctype(self.norm(vs[0].ty)), self.fresh(BOOL)
            self.emit(f"{t} = {c}_make_room(&{vs[0].c}, {vs[1].c});")
            return Val(t, BOOL)
        if name in ("min", "max"):
            a, b = vs
            ty = join(self.norm(a.ty), self.norm(b.ty))
            if any(signed(self.norm(v.ty)) != signed(ty) for v in vs
                   if type(v.ty) is not int):
                self.refuse(f"`{name}` on mixed signs")
            c = self.ctype(ty)
            p, q = self.fresh(ty), self.fresh(ty)
            self.emit(f"{p} = ({c}){a.c}; {q} = ({c}){b.c};")
            return Val(f"({p} {'<' if name == 'min' else '>'} {q} ? {p} : {q})",
                       ty)
        if name in ("shl", "shr") and not signed(self.norm(vs[1].ty)):
            a, b = vs
            op = "<<" if name == "shl" else ">>"
            return Val(f"({b.c} >= 32 ? 0u : (uint32_t)((uint32_t){a.c} {op} "
                       f"{b.c}))", U32)
        if name == "popcount" and not signed(self.norm(vs[0].ty)):
            return Val(f"((uint32_t)__builtin_popcountll({vs[0].c}))", U32)
        if name == "scatter":
            return Val(self.scatter(vs[0].c, vs[1], vs[2].c), U32)
        self.refuse(f"a call to `{name}`")

    def passing(self, fn, n, take=True):
        """What C calls `fn`, what it is passed, and what it gives. It may
           keep what nobody else wants, if `take`."""
        params, ret = self.tc.fn_sig[fn.name]
        vs = self.exprs(n.args, {i for i, p in enumerate(params)
                                 if isinstance(p, Ref) and p.mut})
        cname = self.function(fn, frozenset(
            i for i in self.takes(fn) if take and vs[i].temp))
        if fn.body is not None and not self.checker.recursive(fn.name):
            self.callees.add(cname)
        args = []
        self.lent_held = None
        for i, (v, p) in enumerate(zip(vs, params)):
            if isinstance(p, Ref) and holds(self.norm(v.ty)):
                self.lent_held = i, v.c
                args.append(None)
                continue
            self.holds(p, v)
            byref = (isinstance(p, Ref) and p.mut) or self.lends(p)
            if byref and not v.place and not self.owning(p):
                t = self.fresh(p)
                self.emit(f"{t} = {v.c};")
                v = Val(t, p, place=True)
            if byref and not v.place:
                self.refuse("lending the value of an expression. Bind it first")
            if byref and is_num(self.norm(p)) \
                    and self.norm(v.ty) != self.norm(p):
                self.refuse(f"lending a {v.ty} as a {p}")
            args.append(f"&{v.c}" if byref else v.c)
        return cname, args, ret

    def call_fn(self, fn, n):
        lent = [strip(self.env[a.id].ty) for a in n.args
                if isinstance(a, Name) and a.id in self.env]
        cname, args, ret = self.passing(fn, n, not any(map(holds, lent)))
        if self.lent_held:
            return self.ask(fn, cname, args, ret, self.lent_held)
        t = self.fresh(ret)
        call = f"{cname}({', '.join(args)})"
        if self.owning(ret):
            self.emit(f"{self.ctype(ret)}_free(&{t});")
        if fn.body is None:
            self.asks_for_memory()
        self.emit(f"{t} = {call};")
        if self.owed(ret):
            self.emit(f"hew_newest(&{t}.h);")
        return Val(t, ret, True, made=True)

    # ── functions
    def storage(self, c, t):
        """A variable. An owning one starts empty, which is all zeroes, and
           so does a place in a map, which is nowhere."""
        zero = self.owning(t) or c in self.spots
        return f"    {self.ctype(t)} {c}{' = {0}' if zero else ''};"

    # A choice of where to look next, made on something just loaded. As a
    # branch, the processor guesses and starts fetching; as a conditional
    # move, which the C compiler may prefer, the next load waits for this
    # one. So a branch is what it stays.
    def find_steers(self):
        """The `if`s on loaded data that give an index its value, whether
           directly or as the result of a function."""
        sees, feeds = {}, set()
        for fn in self.fns.values():
            keys, gives, todo = set(), [], [fn.body]
            while todo:
                n = todo.pop()
                if isinstance(n, (list, tuple)):
                    todo += n
                if not hasattr(n, "__dataclass_fields__"):
                    continue
                if isinstance(n, Index):
                    for x in walk(n.key):
                        if isinstance(x, Name):
                            keys.add(x.id)
                        elif isinstance(x, Call) and isinstance(x.fn, Name):
                            feeds.add(x.fn.id)
                elif isinstance(n, Let):
                    gives.append((n.name, n.value))
                elif isinstance(n, Assign) and isinstance(n.target, Name):
                    gives.append((n.target.id, n.value))
                # A clause is not code: what it indexes is never loaded.
                todo += [getattr(n, f) for f in n.__dataclass_fields__
                         if not (isinstance(n, While)
                                 and f in ("invariants", "decreases"))]
            sees[fn.name] = keys, gives
        again = True
        while again:
            size = len(feeds), sum(len(k) for k, _ in sees.values())
            for name, (keys, gives) in sees.items():
                ends = [v for to, v in gives if to in keys]
                if name in feeds:
                    ends.append(self.fns[name].body)
                while ends:
                    n = ends.pop()
                    if isinstance(n, Block):
                        ends += n.stmts[-1:]
                    elif isinstance(n, Return):
                        ends.append(n.e)
                    elif isinstance(n, Name):
                        keys.add(n.id)
                    elif isinstance(n, Call) and isinstance(n.fn, Name):
                        feeds.add(n.fn.id)
                    elif isinstance(n, If):
                        ends += [n.then, n.els]
                        if any(isinstance(x, Index) for x in walk(n.cond)):
                            self.steers.add(id(n))
            again = size != (len(feeds),
                             sum(len(k) for k, _ in sees.values()))

    # Where the choice is between neighbours, and the next is between
    # neighbours at a multiple of the one chosen, as in a heap, the place to
    # look two rounds on is known before the choice is made. So that is
    # fetched, and a choice that is a coin toss need not be a guess.
    def find_strides(self):
        def only(n):
            while isinstance(n, Block) and len(n.stmts) == 1:
                n = n.stmts[0]
            return n

        def named(n, name):
            return isinstance(n, Name) and n.id == name

        def number(n):
            return isinstance(n, Lit) and type(n.value) is int

        def plus(n):
            """`e + 3` as e and 3."""
            if isinstance(n, Bin) and n.op == "+":
                for a, b in ((n.l, n.r), (n.r, n.l)):
                    if number(b):
                        return a, b.value
            return n, 0

        def times(n):
            """`2 * c + 1` as c, 2 and 1."""
            n, b = plus(n)
            if isinstance(n, Bin) and n.op == "*":
                for a, m in ((n.l, n.r), (n.r, n.l)):
                    if number(m) and m.value >= 2 and isinstance(a, Name):
                        return a.id, m.value, b
            return None

        def split(n, op):
            if isinstance(n, Bin) and n.op == op:
                return split(n.l, op) + split(n.r, op)
            return [n]

        def place(n):
            while isinstance(n, FieldGet):
                n = n.obj
            return isinstance(n, Name)

        def shape(n, gives):
            a, b = only(n.then), only(n.els)
            for near, far, op in ((b, a, "&&"), (a, b, "||")):
                base, d = plus(far)
                if not (isinstance(near, Name) and named(base, near.id)
                        and d > 0):
                    continue
                was = [v for to, v in gives if to == near.id]
                line = times(was[0]) if len(was) == 1 else None
                *guards, test = split(n.cond, op)
                looks = [x for x in walk(test) if isinstance(x, Index)]
                if line is None or len(looks) != 2 or any(
                        isinstance(x, Index) for g in guards
                        for x in walk(g)) or any(
                        isinstance(x, (Call, If)) for x in walk(test)):
                    continue
                xs = looks[0].obj
                if place(xs) and same_place(looks[1].obj, xs) and sorted(
                        plus(x.key)[1] for x in looks) == [0, d] and all(
                        named(plus(x.key)[0], near.id) for x in looks):
                    c, step, more = line
                    return c, (near, d, step, more, guards, test, xs,
                               op == "||")
            return None

        flows, found = {}, []
        for fn in self.fns.values():
            if fn.body is None:
                continue
            gives = [(n.name if isinstance(n, Let) else n.target.id, n.value)
                     for n in walk(fn.body) if isinstance(n, Let)
                     or isinstance(n, Assign) and isinstance(n.target, Name)]
            ends = [((fn.name, to), v) for to, v in gives]
            ends.append(((fn.name, None), fn.body))
            for n in walk(fn.body):
                if isinstance(n, Call) and isinstance(n.fn, Name) \
                        and n.fn.id in self.fns:
                    ends += [((n.fn.id, p.name), a) for p, a in
                             zip(self.fns[n.fn.id].params, n.args)]
                elif isinstance(n, Return):
                    ends.append(((fn.name, None), n.e))
                elif isinstance(n, If) and id(n) in self.steers:
                    got = shape(n, gives)
                    if got:
                        found.append((id(n), (fn.name, got[0]), got[1]))
            while ends:
                to, n = ends.pop()
                if isinstance(n, Block):
                    ends += [(to, x) for x in n.stmts[-1:]]
                elif isinstance(n, If):
                    ends += [(to, n.then), (to, n.els)]
                    flows.setdefault(id(n), set()).add(to)
                elif isinstance(n, Name):
                    flows.setdefault((fn.name, n.id), set()).add(to)
                elif isinstance(n, Call) and isinstance(n.fn, Name):
                    flows.setdefault((n.fn.id, None), set()).add(to)
        for n, start, how in found:
            seen, todo = set(), [n]
            while todo:
                for x in flows.get(todo.pop(), set()) - seen:
                    seen.add(x)
                    todo.append(x)
            if start in seen:           # it goes round again
                self.strides[n] = how

    # In a search that halves what is left, which half is a coin toss each time.
    # So neither is guessed, and while they are far apart the middle of each
    # is fetched before it is known which is wanted.
    def find_halves(self):
        def only(n):
            while isinstance(n, Block) and len(n.stmts) == 1:
                n = n.stmts[0]
            return n

        def two(n, op):
            return isinstance(n, Bin) and n.op == op

        def halved(n):
            """`left / 2`, or the rest of it, `left - left / 2`."""
            if two(n, "-") and isinstance(n.l, Name) and two(n.r, "/") \
                    and isinstance(n.r.l, Name) and n.l.id == n.r.l.id:
                n = n.r
            return two(n, "/") and isinstance(n.l, Name) \
                and isinstance(n.r, Lit) and n.r.value == 2

        for fn in self.fns.values():
            if fn.body is None:
                continue
            for loop in (n for n in walk(fn.body) if isinstance(n, While)):
                inside = list(walk(loop.body))
                gives = [(n.name if isinstance(n, Let) else n.target.id,
                          n.value) for n in inside if isinstance(n, Let)
                         or isinstance(n, Assign) and isinstance(n.target, Name)]
                for to, n in gives:
                    if not isinstance(n, If) or n.els is None:
                        continue
                    a, b = only(n.then), only(n.els)
                    for near, far, other in ((b, a, False), (a, b, True)):
                        if not (isinstance(near, Name) and near.id == to
                                and two(far, "+") and isinstance(far.l, Name)
                                and isinstance(far.r, Name)
                                and to in (far.l.id, far.r.id)):
                            continue
                        half = far.r if far.l.id == to else far.l
                        was = [v for x, v in gives if x == half.id]
                        test = list(walk(n.cond))
                        looks = [x for x in test if isinstance(x, Index)]
                        if len(was) != 1 or not halved(was[0]) \
                                or len(looks) != 1 or any(
                                    isinstance(x, (Call, If)) for x in test):
                            continue
                        xs = looks[0].obj
                        while isinstance(xs, FieldGet):
                            xs = xs.obj
                        used = {x.id for x in walk(looks[0].key)
                                if isinstance(x, Name)}
                        if isinstance(xs, Name) and used == {to, half.id}:
                            self.halves[id(n)] = (near, half, n.cond, looks[0],
                                                  other)

    def one_load(self, fn, params):
        """The value of a function that does no more than put neighbouring
           bytes together as a number: one load, which the C compiler does
           not see for itself. Each byte is proved to be there."""
        got = self.gathered(fn, ())
        if got is None or signed(self.norm(self.tc.fn_sig[fn.name][1])):
            return None
        xs, at, sums = got
        first, n = min(sums), len(sums)
        worth = [sums.get(first + i) for i in range(n)]
        if n not in (2, 4, 8):
            return None
        for end, order in (("le", worth), ("be", worth[::-1])):
            if order == [256 ** i for i in range(n)]:
                return Val(f"hew_{end}{8 * n}({self.env[xs].c}.at + "
                           f"{self.env[at].c} + {first})", Prim(f"u{8 * n}"))
        return None

    def gathered(self, fn, within):
        """A list and a place in it, both parameters, and what the byte at
           each distance on is multiplied by in what `fn` adds up."""
        if fn.body is None or fn.fails or fn.name in within:
            return None
        kinds = {p.name: self.norm(strip(t)) for p, t in
                 zip(fn.params, self.tc.fn_sig[fn.name][0])}
        used = set()

        def place(n):
            k = 0
            if isinstance(n, Bin) and n.op == "+" and isinstance(n.r, Lit):
                n, k = n.l, n.r.value
            if isinstance(n, Name) and n.id in kinds and type(k) is int \
                    and is_num(kinds[n.id]) and not signed(kinds[n.id]):
                return n.id, k
            return None

        def byte(n):
            """`xs[at + 3].b`, or `xs[at + 3]`, where that is one byte."""
            n = n.obj if isinstance(n, FieldGet) else n
            if not (isinstance(n, Index) and isinstance(n.obj, Name)):
                return None
            t, at = kinds.get(n.obj.id), place(n.key)
            if at is None or not isinstance(t, App) or t.name != "list" \
                    or not self.one_byte(t.args[0]):
                return None
            used.add((n.obj.id, at[0]))
            return {at[1]: 1}

        def go(n, env):
            if isinstance(n, Block):
                env = dict(env)
                for s in n.stmts[:-1]:
                    if not isinstance(s, Let) or s.handler or s.name in kinds:
                        return None
                    env[s.name] = go(s.value, env)
                    if env[s.name] is None:
                        return None
                return go(n.stmts[-1], env) if n.stmts else None
            if isinstance(n, Name):
                return env.get(n.id)
            if isinstance(n, Bin) and n.op == "+":
                a, b = go(n.l, env), go(n.r, env)
                return None if a is None or b is None or a.keys() & b.keys() \
                    else {**a, **b}
            if isinstance(n, Bin) and n.op == "*":
                for a, b in ((n.l, n.r), (n.r, n.l)):
                    if isinstance(b, Lit) and type(b.value) is int:
                        a = go(a, env)
                        return a and {k: v * b.value for k, v in a.items()}
                return None
            if isinstance(n, Call) and isinstance(n.fn, Name) \
                    and n.fn.id in self.fns and len(n.args) == 2 \
                    and isinstance(n.args[0], Name):
                f = self.fns[n.fn.id]
                got, at = self.gathered(f, (*within, fn.name)), place(n.args[1])
                if got is None or at is None or n.args[0].id not in kinds \
                        or [p.name for p in f.params] != list(got[:2]):
                    return None
                used.add((n.args[0].id, at[0]))
                return {k + at[1]: v for k, v in got[2].items()}
            return byte(n)

        sums = go(fn.body, {})
        return (*used.pop(), sums) if sums and len(used) == 1 else None

    def takes(self, fn):
        """The parameters that `fn` would copy, so would sooner be given.
           Missing one costs a copy, and naming one too many costs only code."""
        if fn.name in self.wants:
            return self.wants[fn.name]
        self.wants[fn.name] = frozenset()       # what a recursive call is told
        if fn.body is None or fn.fails:
            return self.wants[fn.name]
        params, _ = self.tc.fn_sig[fn.name]
        mine = {p.name: i for i, (p, t) in enumerate(zip(fn.params, params))
                if not (isinstance(t, Ref) and t.mut) and self.owning(t)}
        out = {i for p, i in mine.items() if p in self.written(fn)}
        last = Deaths(fn).last if mine else ()

        def kept(n):
            """`n` is given a home. Where did it live?"""
            if isinstance(n, Block):
                return kept(n.stmts[-1]) if n.stmts else None
            if isinstance(n, If):
                return kept(n.then), kept(n.els)
            if isinstance(n, Match):
                return [kept(b) for _, _, b in n.arms]
            if isinstance(n, Return):
                return kept(n.e)
            dead = False
            while isinstance(n, FieldGet):
                dead, n = dead or id(n) in last, n.obj
            if isinstance(n, Name) and n.id in mine \
                    and (dead or id(n) in last):
                out.add(mine[n.id])

        kept(fn.body)
        for n in walk(fn.body) if mine else ():
            if isinstance(n, (Let, Assign)):
                kept(n.value)
            elif isinstance(n, RecordLit):
                for _, e in n.fields:
                    kept(e)
            elif isinstance(n, Match):
                kept(n.scrut)
            elif isinstance(n, Call) and isinstance(n.fn, Name):
                f = self.fns.get(n.fn.id)
                for i in self.takes(f) if f else range(len(n.args)):
                    kept(n.args[i])
        self.wants[fn.name] = frozenset(out)
        return self.wants[fn.name]

    def function(self, fn, given=frozenset()):
        """The C for `fn`, which may take what each parameter in `given`
           holds: whoever calls it has no more use for that."""
        if (fn.name, given) in self.done:
            return self.done[fn.name, given]
        saved = {k: self.__dict__.get(k) for k in
                 ("out", "vars", "env", "n", "lets", "again", "line", "last",
                  "callees", "quiet", "found", "spots", "passes", "stands",
                  "standing_vars", "in_fn")}
        # What a map runs on is not in anybody's row, so nothing is said there
        # of a deadline and nothing may come of one. `keys` is, and polls.
        self.quiet, self.in_fn = "@" in fn.name, fn.name
        self.line = fn.line
        if fn.body is None:
            try:
                return self.host(fn)
            finally:
                self.__dict__.update(saved)
        if fn.fails:
            self.refuse(f"{fn.name}, which can fail")
        loops = self.checker.recursive(fn.name)
        safe = re.sub(r"[^A-Za-z0-9]", "_", fn.name)
        name = self.done[fn.name, given] = f"f{len(self.done)}_{safe}"
        params, ret = self.tc.fn_sig[fn.name]
        self.lets, self.last = {}, Deaths(fn).last
        self.callees, declared = set(), False
        while True:
            self.out, self.vars, self.env, self.n = [], [], {}, 0
            self.again, self.found, self.spots = False, {}, set()
            self.passes = 0
            self.stands, self.standing_vars = [], []
            sig, written = [], self.written(fn)
            for i, (p, t) in enumerate(zip(fn.params, params)):
                c = self.ctype(t)
                mut = isinstance(t, Ref) and t.mut
                mine = self.owed(t) and not isinstance(t, Ref) \
                    and not fn.is_fact
                if mine:
                    self.emit("hew_newest((struct hew_held *)&" + (
                        f"p_{p.name}->h" if self.owning(t) or i in given
                        else f"p_{p.name}.h") + ");")
                if mut:
                    sig.append(f"{c} *restrict p_{p.name}")
                    self.env[p.name] = Local(f"(*p_{p.name})", strip(t))
                elif i in given:
                    sig.append(f"{c} *p_{p.name}")
                    self.env[p.name] = Local(f"(*p_{p.name})", strip(t), True)
                elif self.lends(t):
                    sig.append(f"const {c} *p_{p.name}")
                    place, mine = f"(*p_{p.name})", p.name in written
                    if mine:
                        v = Val(place, strip(t))
                        place = self.fresh(strip(t), "v_" + p.name)
                        self.own(place, v, v.ty)
                    self.env[p.name] = Local(place, strip(t), mine)
                else:
                    sig.append(f"{c} p_{p.name}")
                    self.env[p.name] = Local(f"p_{p.name}", strip(t))
            rc = self.ctype(ret)
            head = f"static {rc} {name}({', '.join(sig) or 'void'})"
            if loops:
                # It may be called before it is defined. A recursive call is
                # a back-edge, so it polls, and it needs somewhere to go.
                if not declared:
                    self.protos.append(head + ";")
                self.deep = declared = True
                self.emit("HEW_SAFEPOINT();")
                self.emit(f'HEW_DEEP({name}_stack, "{fn.name}");')
            v = self.one_load(fn, params) or self.block(fn.body, True)
            self.vars.append(("result", self.norm(ret)))
            # A local is dead once returned, so it is moved, not copied.
            if any(v.c == c for c, _ in self.vars) \
                    or any(v.c == f"(*p_{fn.params[i].name})" for i in given):
                v.temp = True
            self.own("result", v, ret)
            if any(d.linear and d.discharge == fn.name
                   for d in self.types.values()) and self.owed(params[0]):
                p = fn.params[0].name
                if self.passed_on(p, fn.body):
                    self.refuse(f"{fn.name}, which passes on the "
                                f"{params[0]} that it discharges")
                self.emit(f"hew_gone((struct hew_held *)&{self.env[p].c}.h);")
            for h in reversed(self.stands):
                # It may be in a branch that was not taken.
                self.emit(f"if ({h}.s.v) {{ hew_gone(&{h}.s.h); "
                          f"hew_let_down(&{h}.s.h); }}")
            if not self.again:
                break
        # More stack than this and what it calls can use before the next
        # check. The C compiler may fold several calls into one frame.
        size = " + ".join(["1024"] + [f"16 * sizeof({self.ctype(t)}) + 128"
                                      for _, t in self.vars])
        if self.passes:
            size += f" + {self.passes} * 2304"
        size += "".join(f" + sizeof({' '.join(v.split()[:2])}) + 128"
                        for v in self.standing_vars)
        if self.callees:
            size += " + sizeof(union { " + " ".join(
                f"char {c}[{c}_stack];" for c in sorted(self.callees)) + " })"
        lines = [self.storage(c, t) for c, t in self.vars] + self.standing_vars
        lines += [f"    HEW_WHOLE({c});" for c, t in self.vars
                  if self.owning(t) and isinstance(self.norm(t), Named)]
        lines += ["    " + s for s in self.out]
        lines += [f"    {self.ctype(t)}_free(&{c});" for c, t in self.vars
                  if self.owning(t) and c != "result"]
        self.fn_c.append(f"enum {{ {name}_stack = {size} }};\n{head} {{\n" + "\n".join(lines)
                         + "\n    return result;\n}")
        self.__dict__.update(saved)
        return name

    def passed_on(self, name, n):
        """Is `name` itself given to anyone, and not only read or lent?"""
        if isinstance(n, Name):
            return n.id == name
        if isinstance(n, FieldGet) and isinstance(n.obj, Name):
            return False
        if isinstance(n, Call) and isinstance(n.fn, Name) \
                and n.fn.id in self.tc.fn_sig:
            return any(self.passed_on(name, a) for a, p in zip(
                n.args, self.tc.fn_sig[n.fn.id][0])
                if not (isinstance(p, Ref) and isinstance(a, Name)))
        if isinstance(n, (list, tuple)):
            return any(self.passed_on(name, x) for x in n)
        return any(self.passed_on(name, getattr(n, f)) for f in
                   getattr(n, "__dataclass_fields__", ())
                   if f not in ("invariants", "decreases"))

    def released(self, d):
        """Being linear is settled before this file runs, so nothing is left
           of it but the discharge on an exit nobody wrote. What is the
           host's is released by the end of the process, which is the only
           such exit for it: a task cannot have what has an effect."""
        return d.kind == "record" and standard(self.fns[d.discharge]) in HOST

    def host(self, fn):
        """The C for a function the standard library declares. Any other
           body-less function has no implementation here, so is refused."""
        which = standard(fn)
        if which not in HOST:
            self.refuse(f"{fn.name}, which has no body")
        name = self.done[fn.name, frozenset()] = f"f{len(self.done)}_" \
            + which.replace(".", "_")
        params, ret = self.tc.fn_sig[fn.name]
        lib = which.split(".")[0]
        self.talks |= lib == "net"
        if lib in LINK and lib not in self.libs:
            self.libs.append(lib)
        c = HOST[which].replace("NAME", name).replace("RET", self.ctype(ret))
        for i, p in enumerate(params):
            c = c.replace(f"T{i}", self.ctype(p))
        self.fn_c.append(c)
        return name

    def main(self, name):
        fn = self.fns.get(name)
        if fn is None:
            raise Refused(f"{self.path}: no such function {name!r}")
        self.line = fn.line
        cname = self.function(fn)
        params, ret = self.tc.fn_sig[name]
        self.out, self.vars, self.env, self.n = [], [], {}, 0
        self.found, self.spots = {}, set()
        self.lets, self.again, self.last = {}, False, set()
        self.callees = set()
        self.ctype(ret)
        if self.owed(ret):
            self.refuse(f"{name} as an entry point: it gives a {ret}, and "
                        f"nobody is left to discharge it")
        self.emit(f"if (argc != {len(params) + 1}) "
                  f"hew_die(\"expected {len(params)} argument(s)\");")
        for i, (p, t) in enumerate(zip(fn.params, params)):
            self.line = fn.line
            nt = self.norm(t)
            many = isinstance(nt, App) and nt.name == "list"
            et = nt.args[0] if many else nt
            if isinstance(t, Ref) or not is_num(et) or many and \
                    any(isinstance(x, Named) for x in declared(t, self.types)):
                self.refuse(f"{name} as an entry point: {p.name} is a {t}, and "
                            f"only integers and lists of them come from the "
                            f"command line")
            c = self.fresh(t, "v_" + p.name)
            w = INTS[et.name]
            lo = -(1 << w - 1) if signed(et) else 0
            span = f"{'INT64_MIN' if lo == -(1 << 63) else lo}, " \
                   f"{(1 << w - signed(et)) - 1}ULL"
            if many:
                self.emit(f"for (const char *s = hew_open(argv[{i + 1}]); *s;) {{")
                self.emit(f"{self.ctype(t)}_room(&{c}, hew_next({c}.len));")
                self.emit(f"{c}.at[{c}.len++] = ({self.ctype(et)})"
                          f"hew_item(&s, {span}); }}")
            else:
                self.emit(f"{c} = ({self.ctype(t)})hew_arg(argv[{i + 1}], "
                          f"{span});")
            self.env[p.name] = Local(c, t)
            for d in self.refinements(t):
                for e in d.where:
                    outer, self.env = self.env, {"this": Local(c, t)}
                    self.guard(e, f"{p.name} is not a {d.name}")
                    self.env = outer
        for e in fn.requires:
            self.guard(e, f"precondition failed in {name}")
        args = [self.env[p.name].c for p in fn.params]
        lent = ["&" * self.lends(p) + c for c, p in zip(args, params)]
        rc = self.ctype(ret)
        self.emit("hew_deadline();")
        if self.deep:
            self.emit("hew_stack();")
        self.emit(f"{rc} r = {cname}({', '.join(lent)});")
        if name == "main":
            if params or ret != Prim("u8"):
                self.refuse("a `main` that is not `fn main() -> u8`")
            self.emit("return r;")
            return self.main_c()
        self.emit(f'printf("{name}(");')
        for i, (c, p) in enumerate(zip(args, params)):
            if i:
                self.emit('printf(", ");')
            self.emit(self.show(c, self.norm(p)))
        self.emit('printf(") = ");')
        self.emit(self.show("r", self.norm(ret)))
        self.emit('printf("\\n");')
        if self.owning(ret):
            self.emit(f"{rc}_free(&r);")
        for c, t in self.vars:
            if self.owning(t):
                self.emit(f"{self.ctype(t)}_free(&{c});")
        self.emit("return 0;")
        return self.main_c()

    def main_c(self):
        decl = [self.storage(c, t) for c, t in self.vars]
        return ("int main(int argc, char **argv) {\n" + "\n".join(decl) + "\n"
                + "\n".join("    " + s for s in self.out) + "\n}")

    def refinements(self, t):
        """Every refined alias between a type and its representation."""
        out = []
        while isinstance(t, Named):
            d = self.types[t.name]
            if d.kind != "alias":
                break
            if d.where:
                out.insert(0, d)
            t = resolve(d.base, self.types, "", [])
        return out

    def guard(self, e, why):
        v = self.expr(e)
        self.emit(f"if (!{v.c}) hew_die(\"{why}\");")


def declared(t, types):
    """The names a list type is spelled with. A refined one owes a `where`
       that nothing at the entry point checks element by element."""
    out = [t]
    while isinstance(t, Named) and types[t.name].kind == "alias":
        t = resolve(types[t.name].base, types, "", [])
        out.append(t)
    return [x for x in out if isinstance(x, Named) and types[x.name].where] \
        + [a for a in getattr(t, "args", ()) if isinstance(a, Named)]


def same_place(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, Name):
        return a.id == b.id
    if isinstance(a, FieldGet):
        return a.name == b.name and same_place(a.obj, b.obj)
    if isinstance(a, Index):
        return same_place(a.obj, b.obj) and same_place(a.key, b.key)
    return isinstance(a, Lit) and a.value == b.value


# Every back-edge polls one flag (law 12). HEW_DEADLINE_MS sets it from a
# timer. Building with -DHEW_NO_SAFEPOINT measures what the poll costs.
RUNTIME = r"""
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
#include <string.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>

// With HEW_TASKS each thread has a task of its own, and so its own of all this.
#ifdef HEW_TASKS
#undef HEW_ARENA
#define HEW_ARENA
#define HEW_OWN static __thread
#include <pthread.h>
#include <sched.h>
#include <time.h>
HEW_OWN jmp_buf *hew_edge;
HEW_OWN const char *hew_why;
#else
#define HEW_OWN static
#endif
HEW_OWN _Atomic int hew_stop;

#ifdef HEW_HOLDS
// What has to be discharged, and by what. It is the first thing in the value, so
// where it is is where the value is, and a move says so. The newest is on top.
struct hew_held { struct hew_held *up, *down; void (*end)(void *);
                  const char *name; bool ending; };
HEW_OWN struct hew_held *hew_top, *hew_floor_of;    // down to, and not with, this
HEW_OWN jmp_buf *hew_grace;                         // while one is discharged
HEW_OWN const char *hew_failed;
__attribute__((unused)) static void hew_gone(struct hew_held *h) {
    if (h->up) h->up->down = h->down; else hew_top = h->down;
    if (h->down) h->down->up = h->up;
}
__attribute__((unused)) static void hew_moved(struct hew_held *h) {
    if (h->up) h->up->down = h; else hew_top = h;
    if (h->down) h->down->up = h;
}
static void hew_push(struct hew_held *h) {
    h->up = 0; h->down = hew_top; hew_moved(h);
}
__attribute__((unused)) static void hew_newest(struct hew_held *h) {
    hew_gone(h); hew_push(h);
}
__attribute__((unused)) static void hew_hold(
        struct hew_held *h, void (*end)(void *), const char *name) {
    h->end = end; h->name = name; h->ending = false;
    hew_push(h);
}
static void hew_release(void);
#endif
#ifdef HEW_SERVES
// Who connected, if this is serving anyone, and which one. `hew_did` is whether
// this has yet done anything that somebody else could see.
HEW_OWN int hew_visitor = -1;
HEW_OWN uint32_t hew_visit;
HEW_OWN bool hew_did;
#define HEW_DID() (hew_did = true)
#else
#define HEW_DID() ((void)0)
#endif

__attribute__((noreturn, cold)) static void hew_die(const char *why) {
#ifdef HEW_HOLDS
    if (hew_top != hew_floor_of) hew_release();
    if (hew_grace) { hew_failed = why; longjmp(*hew_grace, 1); }
#endif
#ifdef HEW_TASKS
    if (hew_edge) { hew_why = why; longjmp(*hew_edge, 1); }
#endif
    fprintf(stderr, "runtime error: %s\n", why);
    exit(1);
}
#ifdef HEW_TASKS
// When this task is to end, by the monotonic clock, or 0. The flag only says to
// look: it may have been meant for the task that this thread had before.
HEW_OWN _Atomic int64_t hew_due;
static int64_t hew_now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ll + t.tv_nsec;
}
__attribute__((cold, noinline)) static void hew_interrupted(void) {
    atomic_store(&hew_stop, 0);
    int64_t due = atomic_load(&hew_due);
#ifdef HEW_HOLDS
    // What discharges the next has no more time than this did.
    if (hew_grace && due && hew_now_ns() >= due) atomic_store(&hew_stop, 1);
#endif
    if (due && hew_now_ns() >= due)
        hew_die("interrupted: the deadline passed at a back-edge");
}
#else
__attribute__((noreturn, cold)) static void hew_interrupted(void) {
    hew_die("interrupted: the deadline passed at a back-edge");
}
#endif
#ifdef HEW_HOLDS
// Something ends early, and discharges what it has: with time, stack and memory
// put by for it, as it may have run out of any of them. One that fails says so, and
// the next has its turn. The values are where they were, as nothing has returned.
#define HEW_GRACE_MS 100
#define HEW_GRACE_STACK (64 * 1024)
HEW_OWN intptr_t hew_floor;
#ifdef HEW_TASKS
static void hew_watch(void);
#else
static void hew_alarm(int s);
#ifdef HEW_ARENA
static char *hew_end;
static size_t hew_kept;                 // put by, for this
#endif
#endif
__attribute__((cold, noinline)) static void hew_release(void) {
    struct hew_held *to = hew_floor_of;
    jmp_buf *outer = hew_grace;
    if (!outer) {
        hew_floor -= HEW_GRACE_STACK;
#if defined HEW_ARENA && !defined HEW_TASKS
        hew_end += hew_kept;
#endif
#ifdef HEW_TASKS
        hew_watch();
        atomic_store(&hew_due, hew_now_ns() + HEW_GRACE_MS * 1000000ll);
#else
        struct itimerval t = { {0, 0}, {0, HEW_GRACE_MS * 1000} };
        signal(SIGALRM, hew_alarm);
        setitimer(ITIMER_REAL, &t, 0);
#endif
        atomic_store(&hew_stop, 0);
    }
    while (hew_top != to) {
        struct hew_held *h = hew_top;
        hew_gone(h);
        if (h->ending) continue;
        struct hew_held *below = hew_top;
        jmp_buf edge;
        hew_floor_of = below;
        hew_grace = &edge;
        if (!_setjmp(edge)) h->end(h);
        else fprintf(stderr, "discharging a %s: %s\n", h->name, hew_failed);
        hew_top = below;
        if (below) below->up = 0;
    }
    hew_floor_of = to;
    hew_grace = outer;
    if (!outer) hew_floor += HEW_GRACE_STACK;
}
#endif
// Towards zero, and held to the ends of the range, with 0 for a NaN. Every f32
// is an f64, and so is each end, or the power of two just past it.
#define HEW_FROM_FLOAT(T, type, least, most, past) \
    __attribute__((unused)) static inline type hew_float_##T(double x) { \
        return x > (double)(least) ? x < (past) ? (type)x : (most) \
            : x != x ? 0 : (least); }
HEW_FROM_FLOAT(i8, int8_t, INT8_MIN, INT8_MAX, 0x1p7)
HEW_FROM_FLOAT(i16, int16_t, INT16_MIN, INT16_MAX, 0x1p15)
HEW_FROM_FLOAT(i32, int32_t, INT32_MIN, INT32_MAX, 0x1p31)
HEW_FROM_FLOAT(i64, int64_t, INT64_MIN, INT64_MAX, 0x1p63)
HEW_FROM_FLOAT(u8, uint8_t, 0, UINT8_MAX, 0x1p8)
HEW_FROM_FLOAT(u16, uint16_t, 0, UINT16_MAX, 0x1p16)
HEW_FROM_FLOAT(u32, uint32_t, 0, UINT32_MAX, 0x1p32)
HEW_FROM_FLOAT(u64, uint64_t, 0, UINT64_MAX, 0x1p64)
// Every NaN is one NaN, as only this could tell.
#define HEW_BITS(T, type, uint, nan) \
    __attribute__((unused)) static inline uint hew_##T##_bits(type x) { \
        uint n; memcpy(&n, &x, sizeof n); return x != x ? nan : n; } \
    __attribute__((unused)) static inline type hew_##T##_of(uint n) { \
        type x; memcpy(&x, &n, sizeof x); return x; } \
    __attribute__((unused)) static void hew_show_##T(type x) { \
        if (x != x) printf("nan"); \
        else printf(sizeof x == 4 ? "%.9g" : "%.17g", (double)x); }
HEW_BITS(f32, float, uint32_t, UINT32_C(0x7fc00000))
HEW_BITS(f64, double, uint64_t, UINT64_C(0x7ff8000000000000))

static inline int64_t hew_rem(int64_t a, int64_t b) {
    return b == -1 ? 0 : a % b;
}
// Empty, and opaque to the C compiler: a branch around it stays a branch.
#ifdef HEW_NO_STEER
#define HEW_BRANCH() ((void)0)
#else
#define HEW_BRANCH() __asm__ volatile("")
#endif
// Bytes together as a number, whichever way round this machine has them.
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define HEW_LE(n, x) (x)
#define HEW_BE(n, x) __builtin_bswap##n(x)
#else
#define HEW_LE(n, x) __builtin_bswap##n(x)
#define HEW_BE(n, x) (x)
#endif
#define HEW_LOAD(n) \
    __attribute__((unused)) static inline uint##n##_t hew_le##n(const void *p) \
    { uint##n##_t x; memcpy(&x, p, sizeof x); return HEW_LE(n, x); } \
    __attribute__((unused)) static inline uint##n##_t hew_be##n(const void *p) \
    { uint##n##_t x; memcpy(&x, p, sizeof x); return HEW_BE(n, x); }
HEW_LOAD(16) HEW_LOAD(32) HEW_LOAD(64)
__attribute__((unused)) static inline void hew_put64(void *p, uint64_t x) {
    x = HEW_LE(64, x);
    memcpy(p, &x, sizeof x);
}
// Start fetching what may not be there: a hint, which cannot fault.
#define HEW_AHEAD(xs, i) __builtin_prefetch((const void *) \
    ((uintptr_t)(xs) + (i) * sizeof *(xs)))
// The middles of the two halves either side of xs[i], if they are h items long.
#define HEW_HALVES(xs, i, h) do { \
    if ((uint64_t)(h) * sizeof *(xs) > 1024) { \
        HEW_AHEAD(xs, (uint64_t)(i) + (h) / 2); \
        HEW_AHEAD(xs, (uint64_t)(i) - (h) + (h) / 2); } } while (0)
// Opaque, so that what it was chosen by does not become a branch.
#define HEW_CHOSEN(v) __asm__("" : "+r"(v))
// Keep a large record in one piece. The C compiler would hold each field of it
// apart, and put all of them back before every call that is lent the record.
#ifndef HEW_SPLIT
#define HEW_SPLIT 128
#endif
#define HEW_WHOLE(v) do { if (sizeof(v) > HEW_SPLIT) \
    __asm__ volatile("" : : "r"(&(v)) : "memory"); } while (0)
#ifdef HEW_NO_SAFEPOINT
#define HEW_SAFEPOINT() ((void)0)
#else
#define HEW_SAFEPOINT() do { if (__builtin_expect(atomic_load_explicit( \
    &hew_stop, memory_order_relaxed), 0)) hew_interrupted(); } while (0)
#endif
// `scatter`, as in hewrun.py.
static inline uint64_t hew_fold(uint64_t x) { return (uint32_t)(x ^ x >> 32); }
static inline uint32_t hew_scatter(uint64_t seed, uint64_t key, uint32_t mask) {
    // A branch, or both are worked out and one thrown away.
    if (!seed) { HEW_BRANCH(); return (uint32_t)(key ^ key >> 7) & mask; }
    uint64_t k = key ^ seed;
    return (uint32_t)hew_fold((hew_fold((uint32_t)k * 2654435769ull)
        ^ hew_fold((k >> 32) * 2246822519ull)) * 3266489917ull) & mask;
}
// One field of a record, after those before it.
static inline uint64_t hew_stir(uint64_t seed, uint64_t h, uint64_t x) {
    if (!seed) {
        HEW_BRANCH();
        h = (h ^ x) * 11400714819323198485ull;
        return h ^ h >> 32;
    }
    return hew_scatter(seed ^ h * 11400714819323198485ull, x, UINT32_MAX);
}
// The hash of a map that has been given awkward keys. Nothing a program can do
// shows which it is, and whoever chooses the keys cannot know.
static uint64_t hew_seed(void) {
    static _Atomic uint64_t seed;
    uint64_t s = atomic_load_explicit(&seed, memory_order_relaxed), none = 0;
    if (__builtin_expect(s != 0, 1)) return s;
    while (!s)
        if (getrandom(&s, sizeof s, 0) != sizeof s)
            hew_die("cannot choose a hash");
    // Whichever task is first has said what it is.
    return atomic_compare_exchange_strong(&seed, &none, s) ? s : none;
}
static void hew_alarm(int s) { (void)s; atomic_store(&hew_stop, 1); }
#ifdef HEW_TASKS
// One thread looks at every other's deadline, each millisecond.
static struct { pthread_mutex_t lock; int n, room; struct hew_eye {
    _Atomic int *stop; _Atomic int64_t *due; } *of; } hew_eyes = {
    .lock = PTHREAD_MUTEX_INITIALIZER };
static void *hew_watcher(void *a) {
    for (;;) {
        nanosleep(&(struct timespec){0, 1000000}, 0);
        int64_t now = hew_now_ns();
        pthread_mutex_lock(&hew_eyes.lock);
        for (int i = 0; i < hew_eyes.n; i++) {
            int64_t due = atomic_load_explicit(hew_eyes.of[i].due, memory_order_relaxed);
            if (due && now >= due) atomic_store(hew_eyes.of[i].stop, 1);
        }
        pthread_mutex_unlock(&hew_eyes.lock);
    }
    return a;
}
// A thread that ends is looked at no more.
static void hew_unwatch(void *a) {
    pthread_mutex_lock(&hew_eyes.lock);
    for (int i = 0; i < hew_eyes.n; i++)
        if (hew_eyes.of[i].stop == a) hew_eyes.of[i] = hew_eyes.of[--hew_eyes.n];
    pthread_mutex_unlock(&hew_eyes.lock);
}
static pthread_key_t hew_ending;
static void hew_watch_first(void) {
    pthread_t t;
    if (pthread_key_create(&hew_ending, hew_unwatch)
        || pthread_create(&t, 0, hew_watcher, 0) || pthread_detach(t))
        hew_die("cannot start the thread that watches deadlines");
}
static void hew_watch(void) {
    HEW_OWN bool seen;
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    if (seen) return;
    seen = true;
    pthread_once(&once, hew_watch_first);
    pthread_setspecific(hew_ending, &hew_stop);
    pthread_mutex_lock(&hew_eyes.lock);
    if (hew_eyes.n == hew_eyes.room) {
        hew_eyes.room = hew_eyes.room ? hew_eyes.room * 2 : 16;
        hew_eyes.of = realloc(hew_eyes.of, (size_t)hew_eyes.room * sizeof *hew_eyes.of);
        if (!hew_eyes.of) abort();
    }
    hew_eyes.of[hew_eyes.n++] = (struct hew_eye){&hew_stop, &hew_due};
    pthread_mutex_unlock(&hew_eyes.lock);
}
#endif
static void hew_deadline(void) {
    const char *e = getenv("HEW_DEADLINE_MS");
    if (!e) return;
    long ms = atol(e);
    if (ms <= 0) hew_die("HEW_DEADLINE_MS is not a positive number");
#ifdef HEW_TASKS
    hew_watch();
    atomic_store(&hew_due, hew_now_ns() + ms * 1000000ll);
    return;
#endif
    struct itimerval t = { {0, 0}, { ms / 1000, ms % 1000 * 1000 } };
    signal(SIGALRM, hew_alarm);
    setitimer(ITIMER_REAL, &t, 0);
}
__attribute__((unused)) static __int128 hew_int(
        const char *s, char **end, int64_t lo, uint64_t hi) {
    __int128 v;
    errno = 0;
    if (*s == '-') v = strtoll(s, end, 10);
    else if (*s >= '0' && *s <= '9') v = strtoull(s, end, 10);
    else hew_die("an argument is not an integer");
    if (errno) hew_die("an argument does not fit its type");
    if (v < lo || v > (__int128)hi) hew_die("an argument does not fit its type");
    return v;
}
__attribute__((unused)) static __int128 hew_arg(
        const char *s, int64_t lo, uint64_t hi) {
    char *end;
    __int128 v = hew_int(s, &end, lo, hi);
    if (*end) hew_die("an argument is not an integer");
    return v;
}
// A list argument is `[1, 2, 3]`. Each step consumes one item and what
// follows it, so an empty string is the end.
__attribute__((unused)) static const char *hew_open(const char *s) {
    if (*s != '[') hew_die("an argument is not a list");
    s++;
    return s[0] == ']' && !s[1] ? s + 1 : s;
}
__attribute__((unused)) static __int128 hew_item(
        const char **s, int64_t lo, uint64_t hi) {
    char *end;
    while (**s == ' ') (*s)++;
    __int128 v = hew_int(*s, &end, lo, hi);
    while (*end == ' ') end++;
    if (*end == ',') *s = end + 1;
    else if (end[0] == ']' && !end[1]) return *s = end + 1, v;
    else hew_die("an argument is not a list of integers");
    if (!**s) hew_die("an argument is not a list of integers");
    return v;
}
__attribute__((unused)) static uint32_t hew_next(uint32_t n) {
    if (n == UINT32_MAX) hew_die("a list is full");
    return n + 1;
}
// Memory is `malloc`'s. With HEW_ARENA it is all cut from one block, of
// HEW_MEMORY_MB, and what is freed is kept by size to be used again. A program is
// one request, so this is that much of DESIGN 10: a limit, and running out ends
// the request. The block is not touched until it is used, where 10 wants it to be.
#ifdef HEW_ARENA
#include <sys/mman.h>
HEW_OWN char *hew_at, *hew_end;
struct hew_spare { struct hew_spare *next; };
#ifdef HEW_TASKS
HEW_OWN struct hew_spare *hew_first[256], **hew_spares;
#else
static struct hew_spare *hew_first[256], **hew_spares = hew_first;
#endif
#ifdef __SANITIZE_ADDRESS__
#include <sanitizer/asan_interface.h>
#define HEW_HIDE(p, n) __asan_poison_memory_region(p, n)
#define HEW_SHOW(p, n) __asan_unpoison_memory_region(p, n)
#else
#define HEW_HIDE(p, n) ((void)0)
#define HEW_SHOW(p, n) ((void)0)
#endif
// HEW_MEMORY_MB, or all that the machine or the container has. What is said is
// claimed now: Linux promises more than there is, and kills who it lets down.
static char *hew_block(size_t *size) {
    const char *e = getenv("HEW_MEMORY_MB");
    long mb = e ? atol(e) : 0;
    if (e && (mb <= 0 || mb > 1l << 24)) hew_die("HEW_MEMORY_MB is not a size");
    if (!e) {
        mb = sysconf(_SC_PHYS_PAGES) / 1024 * sysconf(_SC_PAGESIZE) / 1024;
        FILE *f = fopen("/sys/fs/cgroup/memory.max", "r");
        long most;
        if (f && fscanf(f, "%ld", &most) == 1 && most >> 20 < mb) mb = most >> 20;
        if (f) fclose(f);
        if (mb <= 0) mb = 1;
#ifdef __SANITIZE_ADDRESS__
        if (mb > 1024) mb = 1024;       // it writes an eighth of this to hide it
#endif
    }
    *size = (size_t)mb << 20;
    char *p = mmap(0, *size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS
                   | (e ? MAP_POPULATE : MAP_NORESERVE), -1, 0);
    if (p == MAP_FAILED) hew_die("out of memory");
    HEW_HIDE(p, *size);
    return p;
}
#ifdef HEW_TASKS
// One pool, of chunks. A block of a chunk or more is chunks of its own, and goes
// back when it is freed. Smaller ones are cut from a chunk, which goes back when the
// task ends. If there are none, it is the task that asked that goes without.
#define HEW_CHUNK ((size_t)16 << 10)
static struct {
    pthread_mutex_t lock;
    char *base;
    size_t n, low;                  // chunks; none below `low` is free
    _Atomic size_t left;            // read without the lock, to see how scarce
    uint64_t *used;
    // What a task has taken, by its first chunk: how many, and the task's others.
    struct hew_run { uint32_t n, up, down; } *runs;
} hew_pool = { .lock = PTHREAD_MUTEX_INITIALIZER };
HEW_OWN uint32_t hew_runs;          // the last one taken, from 1, or 0
#define HEW_CHUNKS(size) (((size) + HEW_CHUNK - 1) / HEW_CHUNK)
// Kept back for discharging: whoever does may have ended for want of memory.
#ifdef HEW_HOLDS
#define HEW_KEPT (hew_grace ? 0 : hew_pool.n / 16 < 64 ? hew_pool.n / 16 : 64)
#else
#define HEW_KEPT 0
#endif

__attribute__((constructor)) static void hew_claim(void) {
    size_t size;
    hew_pool.base = hew_block(&size);
    hew_pool.left = hew_pool.n = size / HEW_CHUNK;
    hew_pool.used = calloc(hew_pool.n / 64 + 1, 8);
    hew_pool.runs = calloc(hew_pool.n + 1, sizeof *hew_pool.runs);
    if (!hew_pool.used || !hew_pool.runs) hew_die("out of memory");
    hew_spares = hew_first;
}
// How many from `i` on are free, up to `n`, or taken.
static size_t hew_stretch(size_t i, size_t n, bool taken) {
    size_t k = 0;
    if (n > hew_pool.n - i) n = hew_pool.n - i;
    while (k < n) {
        uint64_t w = hew_pool.used[(i + k) / 64] ^ (taken ? ~0ull : 0);
        size_t at = (i + k) % 64;
        w >>= at;
        if (w) { k += (size_t)__builtin_ctzll(w); break; }
        k += 64 - at;
    }
    return k < n ? k : n;
}
static void hew_flip(size_t i, size_t n) {
    for (; n--; i++) hew_pool.used[i / 64] ^= 1ull << i % 64;
}
// `n` chunks: at `p`, or anywhere if it is null.
static char *hew_take(char *p, size_t n) {
    size_t i, k;
    char *got = 0;
    pthread_mutex_lock(&hew_pool.lock);
    if (n + HEW_KEPT <= hew_pool.left) {
        if (p) {
            i = (size_t)(p - hew_pool.base) / HEW_CHUNK;
            k = hew_stretch(i, n, false);
        } else {
            hew_pool.low += hew_stretch(hew_pool.low, hew_pool.n, true);
            for (i = hew_pool.low; (k = hew_stretch(i, n, false)) < n; ) {
                i += k;
                i += hew_stretch(i, hew_pool.n, true);
                if (i >= hew_pool.n) break;
            }
        }
        if (k == n) {
            hew_flip(i, n);
            hew_pool.left -= n;
            got = hew_pool.base + i * HEW_CHUNK;
        }
    }
    pthread_mutex_unlock(&hew_pool.lock);
    return got;
}
static void hew_give(void *p, size_t n) {
    size_t i = (size_t)((char *)p - hew_pool.base) / HEW_CHUNK;
    HEW_HIDE(p, n * HEW_CHUNK);
    pthread_mutex_lock(&hew_pool.lock);
    hew_flip(i, n);
    hew_pool.left += n;
    if (i < hew_pool.low) hew_pool.low = i;
    pthread_mutex_unlock(&hew_pool.lock);
}
// The same, and the task remembers it, so that it goes when the task does.
static char *hew_take_run(size_t n) {
    char *p = hew_take(0, n);
    if (!p) return 0;
    uint32_t i = (uint32_t)((size_t)(p - hew_pool.base) / HEW_CHUNK) + 1;
    hew_pool.runs[i] = (struct hew_run){(uint32_t)n, 0, hew_runs};
    if (hew_runs) hew_pool.runs[hew_runs].up = i;
    hew_runs = i;
    return p;
}
static struct hew_run *hew_run_at(char *p) {
    return &hew_pool.runs[(size_t)(p - hew_pool.base) / HEW_CHUNK + 1];
}
static void hew_give_run(char *p) {
    struct hew_run r = *hew_run_at(p);
    if (r.up) hew_pool.runs[r.up].down = r.down; else hew_runs = r.down;
    if (r.down) hew_pool.runs[r.down].up = r.up;
    hew_give(p, r.n);
}
// Back to how it was: what has been taken since goes.
typedef struct { char *at, *end; uint32_t runs; } hew_was;
static inline hew_was hew_here(void) {
    return (hew_was){hew_at, hew_end, hew_runs};
}
static void hew_back(hew_was w) {
    while (hew_runs != w.runs)
        hew_give_run(hew_pool.base + (size_t)(hew_runs - 1) * HEW_CHUNK);
    if (w.at) HEW_HIDE(w.at, (size_t)(w.end - w.at));
    hew_at = w.at; hew_end = w.end;
}
#define HEW_PASS \
    hew_was hew_mark = hew_here(); \
    struct hew_spare *hew_mine[256] = {0}, **hew_were = hew_spares; \
    hew_spares = hew_mine;
#define HEW_PASSED(...) \
    __VA_ARGS__ hew_spares = hew_were; \
    if (hew_runs == hew_mark.runs && hew_end == hew_mark.end) { \
        HEW_HIDE(hew_mark.at, (size_t)(hew_at - hew_mark.at)); \
        hew_at = hew_mark.at; \
    } else hew_back(hew_mark);
#else
__attribute__((noinline, cold)) static void hew_arena(void) {
    size_t size;
    hew_at = hew_block(&size);
    hew_end = hew_at + size;
#ifdef HEW_HOLDS
    hew_kept = size / 16 < 1 << 20 ? size / 16 : 1 << 20;
    hew_end -= hew_kept;
#endif
}
// One pass of a loop that keeps nothing it allocates. What it takes is above the
// mark, since it starts with no spares, so all of it goes by going back there.
#define HEW_PASS \
    if (__builtin_expect(!hew_at, 0)) hew_arena(); \
    char *hew_mark = hew_at; \
    struct hew_spare *hew_mine[256] = {0}, **hew_were = hew_spares; \
    hew_spares = hew_mine;
#define HEW_PASSED(...) \
    __VA_ARGS__ hew_spares = hew_were; \
    HEW_HIDE(hew_mark, (size_t)(hew_at - hew_mark)); hew_at = hew_mark;
#endif
// Four sizes to each doubling, in sixteens. The same size is always the same
// class, so nothing need be written beside a block to say how big it is.
static inline uint32_t hew_class(size_t size, size_t *full) {
    if (size <= 128) {
        uint32_t c = size ? (uint32_t)((size - 1) >> 4) : 0;
        *full = ((size_t)c + 1) << 4;
        return c;
    }
    uint32_t top = 63 - (uint32_t)__builtin_clzll(size - 1), low = top - 2;
    size_t q = (size - 1) >> low;
    *full = (q + 1) << low;
    return (top - 7) * 4 + (uint32_t)(q - 4) + 8;
}
// The block is used up. What was freed is still there, in the wrong sizes.
static inline size_t hew_full(uint32_t c) {
    return c < 8 ? ((size_t)c + 1) << 4
                 : (size_t)((c - 8) % 4 + 5) << ((c - 8) / 4 + 5);
}
// Give back `n` bytes, a multiple of 16, as the largest classes that fit.
static void hew_shred(char *p, size_t n) {
    while (n) {
        size_t full;
        uint32_t c = hew_class(n, &full);
        if (full > n) full = hew_full(--c);
        struct hew_spare *s = (struct hew_spare *)p;
        HEW_SHOW(s, sizeof *s);
        s->next = hew_spares[c];
        hew_spares[c] = s;
        HEW_HIDE(p, full);
        p += full;
        n -= full;
    }
}
static void *hew_split(uint32_t c, size_t full) {
    for (; c < 256; c++) {
        struct hew_spare *s = hew_spares[c];
        if (!s) continue;
        HEW_SHOW(s, sizeof *s);
        hew_spares[c] = s->next;
        hew_shred((char *)s + full, hew_full(c) - full);
        return s;
    }
    return 0;
}
// A list of spares in order of address, by merging. `next` is all there is.
static struct hew_spare *hew_sorted(struct hew_spare *s, size_t n) {
    if (n < 2) {
        if (s) { HEW_SHOW(s, sizeof *s); s->next = 0; }
        return s;
    }
    struct hew_spare *b = s, *out = 0, **to = &out;
    for (size_t i = 0; i < n / 2; i++) { HEW_SHOW(b, sizeof *b); b = b->next; }
    s = hew_sorted(s, n / 2);
    b = hew_sorted(b, n - n / 2);
    while (s && b) {
        struct hew_spare **least = s < b ? &s : &b;
        *to = *least;
        to = &(*to)->next;
        *least = *to;
    }
    *to = s ? s : b;
    return out;
}
// Neighbours become one block, class by class into order and then all together.
__attribute__((noinline, cold)) static void hew_join(void) {
    struct hew_spare *all = 0;
    size_t n = 0;
    // The low bits of an address are free, and say nothing of a size, so the
    // size goes beside `next`: the least there is has room for both.
    for (uint32_t c = 0; c < 256; c++)
        for (struct hew_spare *s = hew_spares[c], *t; s; s = t, n++) {
            HEW_SHOW(s, 16);
            t = s->next;
            ((size_t *)s)[1] = hew_full(c);
            s->next = all;
            all = s;
        }
    memset(hew_spares, 0, 256 * sizeof *hew_spares);
    for (struct hew_spare *s = hew_sorted(all, n), *t; s; s = t) {
        char *p = (char *)s;
        size_t size = 0;
        t = s;
        while (t && (char *)t == p + size) {
            size += ((size_t *)t)[1];
            t = t->next;
        }
        HEW_HIDE(p, size);
        if (p + size == hew_at) hew_at = p;
        else hew_shred(p, size);
    }
}
#ifdef HEW_TASKS
// Another chunk to cut from. What is left of the last one is spare.
static bool hew_widen(void) {
    char *p = hew_take_run(1);
    if (!p) return false;
    hew_shred(hew_at, (size_t)(hew_end - hew_at));
    hew_at = p;
    hew_end = p + HEW_CHUNK;
    return true;
}
#endif
__attribute__((noinline, cold)) static void *hew_scrape(uint32_t c, size_t full) {
    void *p = hew_split(c, full);
    if (p) return p;
#ifdef HEW_TASKS
    if (hew_widen()) goto cut;
#endif
    hew_join();
    if ((size_t)(hew_end - hew_at) < full) return hew_split(c, full);
#ifdef HEW_TASKS
cut:
#endif
    p = hew_at;
    hew_at += full;
    return p;
}
static inline void *hew_ask(size_t size) {
    size_t full;
#ifdef HEW_TASKS
    if (size > HEW_CHUNK / 2) {
        char *p = hew_take_run(HEW_CHUNKS(size));
        if (p) HEW_SHOW(p, size);
        return p;
    }
#endif
    uint32_t c = hew_class(size, &full);
    struct hew_spare *s = hew_spares[c];
    if (s) {
        HEW_SHOW(s, size > sizeof *s ? size : sizeof *s);
        hew_spares[c] = s->next;
        return s;
    }
#ifndef HEW_TASKS
    if (__builtin_expect(!hew_at, 0)) hew_arena();
#endif
    void *p = hew_at;
    if (__builtin_expect((size_t)(hew_end - hew_at) < full, 0)) {
        if (!(p = hew_scrape(c, full))) return 0;
    } else hew_at += full;
    HEW_SHOW(p, size);
    return p;
}
__attribute__((unused)) static inline void hew_put(void *p, size_t size) {
    size_t full;
    if (!p) return;
#ifdef HEW_TASKS
    if (size > HEW_CHUNK / 2) { hew_give_run(p); return; }
#endif
    uint32_t c = hew_class(size, &full);
    if ((char *)p + full == hew_at) {
        HEW_HIDE(p, full);
        hew_at = p;
        return;
    }
    struct hew_spare *s = p;
    HEW_SHOW(s, sizeof *s);
    s->next = hew_spares[c];
    hew_spares[c] = s;
    HEW_HIDE(p, full);
}
__attribute__((unused)) static inline void *hew_get(size_t size) {
    void *p = hew_ask(size);
    if (__builtin_expect(!p, 0)) hew_die("out of memory");
    return p;
}
__attribute__((unused)) static void *hew_ask_regrow(
        void *p, size_t was, size_t size) {
    size_t had, full;
    if (!p) return hew_ask(size);
#ifdef HEW_TASKS
    // Chunks of its own grow by chunks. One that is to have its own must move:
    // where it is, it shares.
    if (size > HEW_CHUNK / 2) {
        size_t n = HEW_CHUNKS(was), more = HEW_CHUNKS(size) - n;
        if (was > HEW_CHUNK / 2
            && (!more || hew_take((char *)p + n * HEW_CHUNK, more))) {
            hew_run_at(p)->n += (uint32_t)more;
            HEW_SHOW(p, size);
            return p;
        }
        goto move;
    }
#endif
    if (hew_class(was, &had) == hew_class(size, &full)) {
        HEW_SHOW(p, size);
        return p;
    }
    if ((char *)p + had == hew_at) {
        if ((size_t)(hew_end - (char *)p) >= full) {
            hew_at = (char *)p + full;
            HEW_SHOW(p, size);
            return p;
        }
    }
#ifdef HEW_TASKS
move:;
#endif
    void *q = hew_ask(size);
    if (!q) return 0;
    memcpy(q, p, was);
    hew_put(p, was);
    return q;
}
#elif defined HEW_MEMORY
#define HEW_PASS
#define HEW_PASSED(...)
// What was held when the most was, by the line that asked for it, on standard
// error at the end. A page that nobody wrote to costs nothing, so what was
// asked for and what was touched are told apart.
#include <sys/mman.h>
#define HEW_LARGE 65536                 // below this, taken as all touched
#define HEW_SITES 4096
struct hew_block { struct hew_block *next, **back; size_t size; uint32_t site; }
    __attribute__((aligned(16)));
struct hew_site { const char *who; size_t asked, small, touched, blocks; };
static struct hew_site hew_live[HEW_SITES], hew_then[HEW_SITES];
static struct hew_block *hew_large;
static size_t hew_most, hew_moved;
static uint32_t hew_site_of(const char *who) {
    uint32_t i = (uint32_t)((uintptr_t)who * 2654435761u >> 7) % HEW_SITES;
    for (uint32_t n = 0; hew_live[i].who && hew_live[i].who != who; n++) {
        if (n == HEW_SITES) { fprintf(stderr, "too many lines ask for memory\n"); abort(); }
        i = (i + 1) % HEW_SITES;
    }
    hew_live[i].who = who;
    return i;
}
static size_t hew_resident(struct hew_block *b) {
    static unsigned char in[65536];
    size_t page = 4096, n = 0;
    uintptr_t at = (uintptr_t)b & ~(page - 1);
    uintptr_t end = (uintptr_t)(b + 1) + b->size;
    while (at < end) {
        size_t some = (end - at + page - 1) / page;
        if (some > sizeof in) some = sizeof in;
        if (mincore((void *)at, some * page, in)) return b->size;
        for (size_t i = 0; i < some; i++) n += in[i] & 1;
        at += some * page;
    }
    return n * page < b->size ? n * page : b->size;
}
static void hew_look(void) {
    size_t all = 0;
    hew_moved = 0;
    for (uint32_t i = 0; i < HEW_SITES; i++) hew_live[i].touched = hew_live[i].small;
    for (struct hew_block *b = hew_large; b; b = b->next)
        hew_live[b->site].touched += hew_resident(b);
    for (uint32_t i = 0; i < HEW_SITES; i++) all += hew_live[i].touched;
    if (all > hew_most) { hew_most = all; memcpy(hew_then, hew_live, sizeof hew_then); }
}
// Before what is held changes, and not each time: when a 64th of the most has come
// or gone since the last look.
static void hew_changes(size_t size) {
    hew_moved += size;
    if (hew_moved >= hew_most / 64) hew_look();
}
static void hew_comes(struct hew_block *b, size_t size, uint32_t site) {
    struct hew_site *s = &hew_live[site];
    b->size = size; b->site = site; b->back = 0;
    s->asked += size; s->blocks++;
    if (size < HEW_LARGE) { s->small += size; return; }
    b->next = hew_large; b->back = &hew_large;
    if (hew_large) hew_large->back = &b->next;
    hew_large = b;
}
static void hew_goes(struct hew_block *b) {
    struct hew_site *s = &hew_live[b->site];
    s->asked -= b->size; s->blocks--;
    if (!b->back) { s->small -= b->size; return; }
    *b->back = b->next;
    if (b->next) b->next->back = b->back;
}
static int hew_more(const void *a, const void *b) {
    size_t x = ((const struct hew_site *)a)->touched;
    size_t y = ((const struct hew_site *)b)->touched;
    return (x < y) - (x > y);
}
static void hew_say_memory(void) {
    hew_look();
    size_t asked = 0, own = 0;
    for (uint32_t i = 0; i < HEW_SITES; i++) asked += hew_then[i].asked;
    char line[256];
    FILE *f = fopen("/proc/self/status", "r");
    while (f && fgets(line, sizeof line, f)) sscanf(line, "VmHWM: %zu", &own);
    if (f) fclose(f);
    fprintf(stderr, "at the peak: %.1f MB touched, of %.1f MB asked for. "
            "The process, with all it runs on: %.1f MB\n"
            "touched MB   asked MB     blocks  asked for by\n",
            hew_most / 1048576.0, asked / 1048576.0, own / 1024.0);
    qsort(hew_then, HEW_SITES, sizeof *hew_then, hew_more);
    for (uint32_t i = 0; i < HEW_SITES && hew_then[i].touched * 1000 > hew_most; i++)
        fprintf(stderr, "%10.1f %10.1f %10zu  %s\n", hew_then[i].touched / 1048576.0,
                hew_then[i].asked / 1048576.0, hew_then[i].blocks, hew_then[i].who);
}
__attribute__((constructor)) static void hew_watch(void) { atexit(hew_say_memory); }
static const char *hew_for = "the command line";
#define HEW_FOR(who) (hew_for = (who))
static void *hew_ask_regrow(void *p, size_t was, size_t size) {
    (void)was;
    struct hew_block *b = p ? (struct hew_block *)p - 1 : 0, old;
    hew_changes(b && b->size > size ? b->size : size);
    if (b) { old = *b; hew_goes(b); }
    struct hew_block *c = realloc(b, sizeof *b + size);
    if (!c) { if (b) hew_comes(b, old.size, old.site); return 0; }
    hew_comes(c, size, hew_site_of(hew_for));
    return c + 1;
}
__attribute__((unused)) static void *hew_get(size_t size) {
    void *p = hew_ask_regrow(0, 0, size);
    if (!p) hew_die("out of memory");
    return p;
}
__attribute__((unused)) static void hew_put(void *p, size_t size) {
    (void)size;
    if (!p) return;
    struct hew_block *b = (struct hew_block *)p - 1;
    hew_changes(b->size);
    hew_goes(b);
    free(b);
}
#else
#define HEW_PASS
#define HEW_PASSED(...)
__attribute__((unused)) static inline void *hew_get(size_t size) {
    void *p = malloc(size);
    if (!p) hew_die("out of memory");
    return p;
}
__attribute__((unused)) static inline void hew_put(void *p, size_t size) {
    (void)size;
    free(p);
}
__attribute__((unused)) static inline void *hew_ask_regrow(
        void *p, size_t was, size_t size) {
    (void)was;
    return realloc(p, size);
}
#endif
#ifndef HEW_FOR
#define HEW_FOR(who) ((void)0)
#elif defined HEW_TASKS || defined HEW_POOL
#error "HEW_MEMORY does not know tasks or pools"
#endif
__attribute__((unused)) static inline void *hew_regrow(
        void *p, size_t was, size_t size) {
    p = hew_ask_regrow(p, was, size);
    if (!p) hew_die("out of memory");
    return p;
}
// Where there is not twice as much, or others want it too, an eighth more will do.
// Not just what is needed, or each append from there on copies the list.
static inline uint64_t hew_eighth(uint32_t cap, uint64_t need) {
    uint64_t want = (uint64_t)cap + cap / 8;
    if (want < need) want = need;
    return want > UINT32_MAX ? UINT32_MAX : want;
}
__attribute__((unused)) static inline bool hew_may_double(size_t size) {
#ifdef HEW_TASKS
    return size <= HEW_CHUNK || atomic_load_explicit(
        &hew_pool.left, memory_order_relaxed) >= hew_pool.n / 2;
#endif
    (void)size;
    return true;
}
// A slot that will hold a list starts as an empty one, which is all zeroes.
__attribute__((unused)) static void *hew_grow(
        void *p, uint32_t *cap, uint32_t n, size_t size, int zero) {
    uint64_t want = (uint64_t)*cap * 2;
    if (want < n) want = n;
    if (want > UINT32_MAX) want = UINT32_MAX;
    void *q = hew_may_double(want * size)
        ? hew_ask_regrow(p, *cap * size, want * size) : 0;
    if (!q) q = hew_regrow(p, *cap * size, (want = hew_eighth(*cap, n)) * size);
    p = q;
    if (zero) memset((char *)p + *cap * size, 0, (want - *cap) * size);
    *cap = (uint32_t)want;
    return p;
}
// `make_room`, for a list without it: where the list is now, or null if it is
// where it was and there is no more. It asks for as much as growing would.
__attribute__((unused)) static void *hew_make_room(
        void *p, uint32_t *cap, uint32_t len, uint32_t more, size_t size,
        int zero) {
    uint64_t need = (uint64_t)len + more, want = (uint64_t)*cap * 2;
    if (need > UINT32_MAX) return 0;
    if (want < need) want = need;
    if (want > UINT32_MAX) want = UINT32_MAX;
    void *q = hew_may_double(want * size)
        ? hew_ask_regrow(p, *cap * size, want * size) : 0;
    if (!q && want > hew_eighth(*cap, need))
        q = hew_ask_regrow(p, *cap * size, (want = hew_eighth(*cap, need)) * size);
    if (!q) return 0;
    if (zero) memset((char *)q + *cap * size, 0, (want - *cap) * size);
    *cap = (uint32_t)want;
    return q;
}
"""


# For types that contain themselves, and functions that call themselves.
# Work on a part of a value is put on a list, not done by a call, so a deep
# value costs heap and never C stack.
DEEP = r"""
#include <pthread.h>

// How deep it may call before it goes by the list. It adds up to far less than
// what is left below `hew_floor`.
#define HEW_CALLS 100

// A node is one `malloc`. With HEW_POOL it is cut from a block and goes back on
// a list of its type's own, and no block is given back. It is there to time
// what memory of a request's own might save (DESIGN 10), and is not that.
#if defined HEW_POOL && defined HEW_ARENA
#error "a pool keeps its blocks, and an arena takes them back"
#endif
#ifdef HEW_POOL
#define HEW_POOL_OF(T) \
    static union T##_slot { union T##_slot *next; struct T##_node node; } \
        *T##_spare, *T##_block; \
    static uint32_t T##_left; \
    __attribute__((noinline, cold)) static void T##_more(void) { \
        T##_left = (1u << 20) / sizeof *T##_block; \
        T##_block = hew_get(T##_left * sizeof *T##_block); \
    } \
    static inline T T##_take(void) { \
        union T##_slot *s = T##_spare; \
        if (s) { T##_spare = s->next; return &s->node; } \
        if (!T##_left) T##_more(); \
        return &T##_block[--T##_left].node; \
    } \
    static inline void T##_give(T a) { \
        union T##_slot *s = (union T##_slot *)a; \
        s->next = T##_spare; \
        T##_spare = s; \
    }
#define HEW_NODE(T) T##_take()
#define HEW_NODE_FREE(T, a) T##_give(a)
#else
#define HEW_POOL_OF(T)
#define HEW_NODE(T) hew_get(sizeof(struct T##_node))
#define HEW_NODE_FREE(T, a) hew_put(a, sizeof(struct T##_node))
#endif
typedef void hew_do(void *, const void *);
struct hew_job { hew_do *f; void *a; const void *b; };
HEW_OWN struct hew_job *hew_jobs;
HEW_OWN size_t hew_njobs, hew_maxjobs;
#ifdef HEW_TASKS
HEW_OWN size_t hew_jobsize;
#endif

__attribute__((noinline, cold)) static void hew_more_jobs(void) {
    // Not from an arena: it outlives the pass of a loop that made it grow. A
    // task's is from the pool, and it gives it back.
#ifdef HEW_TASKS
    size_t was = hew_jobsize, size = was ? was * 2 : HEW_CHUNK;
    void *p = hew_take(0, size / HEW_CHUNK);
    if (!p) hew_die("out of memory");
    HEW_SHOW(p, size);
    if (was) { memcpy(p, hew_jobs, was); hew_give(hew_jobs, was / HEW_CHUNK); }
    hew_jobs = p;
    hew_jobsize = size;
    hew_maxjobs = size / sizeof *hew_jobs;
    return;
#endif
    hew_maxjobs = hew_maxjobs ? hew_maxjobs * 2 : 64;
    hew_jobs = realloc(hew_jobs, hew_maxjobs * sizeof *hew_jobs);
    if (!hew_jobs) hew_die("out of memory");
}
__attribute__((unused)) static inline void hew_later(
        hew_do *f, void *a, const void *b) {
    if (hew_njobs == hew_maxjobs) hew_more_jobs();
    hew_jobs[hew_njobs++] = (struct hew_job){f, a, b};
}
__attribute__((unused)) static inline void hew_finish(size_t from) {
    while (hew_njobs > from) {
        struct hew_job j = hew_jobs[--hew_njobs];
        j.f(j.a, j.b);
    }
}

// What does descend checks first that there is stack left to do it in.
HEW_OWN intptr_t hew_floor;
static void hew_stack(void) {
    pthread_attr_t a;
    void *low;
    size_t size;
    if (pthread_getattr_np(pthread_self(), &a)
        || pthread_attr_getstack(&a, &low, &size))
        hew_die("cannot find the stack's limit");
    pthread_attr_destroy(&a);
    hew_floor = (intptr_t)low + 128 * 1024;
}
#define HEW_DEEP(need, what) do { if (__builtin_expect( \
    (intptr_t)__builtin_frame_address(0) - hew_floor < (intptr_t)(need), 0)) \
    hew_die("out of stack: too deep at " what); } while (0)

#if defined HEW_TASKS && defined HEW_HOLDS
// What is held: by a task that has memory of its own and no thread, as nobody is
// asking it anything most of the time. Whoever asks runs it, one at a time.
struct hew_stand {
    struct hew_held h;                  // first: whoever began it discharges it
    pthread_mutex_t lock;
    pthread_cond_t free;
    bool busy;
    const char *down;                   // why there is nothing there, if so
    hew_was was;
    struct hew_spare *spares[256];
    struct hew_held *top;
    struct hew_job *jobs;
    size_t njobs, maxjobs, jobsize;
    void (*begin)(void *);
    void *self, *v;
};
typedef struct hew_stand *hew_standing;
#ifndef HEW_ASK_MS
#define HEW_ASK_MS 10000
#endif
// Run `f` with what `s` has, for so long. Null, or why it ended early, and then
// all that `s` had has been discharged and is gone.
__attribute__((noinline)) static const char *hew_inside(
        struct hew_stand *s, void (*f)(void *), void *a, int64_t ms) {
    hew_was was = hew_here();
    struct hew_spare **spares = hew_spares;
    struct hew_job *jobs = hew_jobs;
    size_t njobs = hew_njobs, maxjobs = hew_maxjobs, jobsize = hew_jobsize;
    int64_t until = atomic_load_explicit(&hew_due, memory_order_relaxed);
    struct hew_held *top = hew_top, *floor_of = hew_floor_of;
    jmp_buf edge, *outer = hew_edge, *grace = hew_grace;
    hew_at = s->was.at; hew_end = s->was.end; hew_runs = s->was.runs;
    hew_spares = s->spares;
    hew_jobs = s->jobs; hew_njobs = s->njobs;
    hew_maxjobs = s->maxjobs; hew_jobsize = s->jobsize;
    hew_top = s->top; hew_floor_of = 0; hew_grace = 0;
    hew_why = 0;
    hew_edge = &edge;
    atomic_store(&hew_due, hew_now_ns() + ms * 1000000);
    if (!_setjmp(edge)) f(a);
    const char *why = hew_why;
    hew_why = 0;
    if (why) {
        if (hew_jobs) hew_give(hew_jobs, hew_jobsize / HEW_CHUNK);
        hew_jobs = 0; hew_njobs = hew_maxjobs = hew_jobsize = 0;
        hew_back((hew_was){0});
        memset(s->spares, 0, sizeof s->spares);
    }
    s->was = hew_here(); s->top = hew_top;
    s->jobs = hew_jobs; s->njobs = hew_njobs;
    s->maxjobs = hew_maxjobs; s->jobsize = hew_jobsize;
    hew_edge = outer; hew_grace = grace;
    hew_top = top; hew_floor_of = floor_of;
    atomic_store(&hew_due, until);
    // It may have been told to stop, and that was meant for what is over.
    atomic_store(&hew_stop, until != 0);
    hew_at = was.at; hew_end = was.end; hew_runs = was.runs;
    hew_spares = spares;
    hew_jobs = jobs; hew_njobs = njobs; hew_maxjobs = maxjobs; hew_jobsize = jobsize;
    return why;
}
static void hew_all_down(void *a) { (void)a; hew_die("ended"); }
// It ends, and what it has is discharged, as at any other end.
static void hew_let_down(void *h) {
    struct hew_stand *s = h;
    hew_inside(s, hew_all_down, 0, HEW_ASK_MS);
    pthread_mutex_destroy(&s->lock);
    pthread_cond_destroy(&s->free);
}
static void hew_hold_up(struct hew_stand *s, void (*begin)(void *), void *self,
                        void *v) {
    pthread_condattr_t a;
    hew_watch();
    pthread_mutex_init(&s->lock, 0);
    pthread_condattr_init(&a);
    pthread_condattr_setclock(&a, CLOCK_MONOTONIC);
    pthread_cond_init(&s->free, &a);
    pthread_condattr_destroy(&a);
    s->begin = begin; s->self = self; s->v = v;
    const char *why = hew_inside(s, begin, self, HEW_ASK_MS);
    if (why) hew_die(why);
    hew_hold(&s->h, hew_let_down, "standing task");
}
static void hew_not_busy(struct hew_stand *s) {
    pthread_mutex_lock(&s->lock);
    s->busy = false;
    pthread_cond_signal(&s->free);
    pthread_mutex_unlock(&s->lock);
}
// Ask `s` to run `f`, and `take` what it answers into memory of the asker's own,
// if it has any. Whoever waits leaves at their deadline, and once it has begun it
// ends by its own: half of it done would be there for the next to find.
__attribute__((unused, noinline)) static void hew_ask_of(
        struct hew_stand *s, void (*f)(void *), void (*take)(void *),
        void (*drop)(void *), void *a) {
    int64_t due = atomic_load(&hew_due);
    struct timespec t = {due / 1000000000, due % 1000000000};
    hew_watch();
    pthread_mutex_lock(&s->lock);
    while (s->busy)
        if (!due) pthread_cond_wait(&s->free, &s->lock);
        else if (pthread_cond_timedwait(&s->free, &s->lock, &t) && s->busy) {
            // It may have been told that it was next.
            pthread_cond_signal(&s->free);
            pthread_mutex_unlock(&s->lock);
            hew_die("interrupted: the deadline passed waiting for what is held");
        }
    s->busy = true;
    pthread_mutex_unlock(&s->lock);
    const char *why = 0;
    if (s->down) why = s->down = hew_inside(s, s->begin, s->self, HEW_ASK_MS);
    if (!why && (why = hew_inside(s, f, a, HEW_ASK_MS))) {
        s->down = hew_inside(s, s->begin, s->self, HEW_ASK_MS);
    } else if (!why && take) {
        // There may be no room for it here, and the next must not wait on that.
        jmp_buf edge, *outer = hew_edge, *grace = hew_grace;
        struct hew_held *top = hew_top, *floor_of = hew_floor_of;
        hew_floor_of = top; hew_grace = 0; hew_edge = &edge;
        if (!_setjmp(edge)) take(a);
        why = hew_why;
        hew_why = 0;
        hew_edge = outer; hew_grace = grace;
        hew_top = top; hew_floor_of = floor_of;
        hew_inside(s, drop, a, HEW_ASK_MS);
    }
    hew_not_busy(s);
    // It was the time of what is held, and not of whoever asked.
    if (why && !strncmp(why, "interrupted", 11))
        why = "had what is held for too long, and it was begun again";
    if (why) hew_die(why);
}
#endif

#ifdef HEW_TASKS
// Run `f` as a task, on this thread: with nothing to begin with, and until `due`
// if that is not 0. Null if it finished, or why it did not. All that it took is
// given back, or is `kept`'s, if it finished and that is not null.
__attribute__((unused, noinline)) static const char *hew_task(
        void (*f)(void *), void *a, int64_t due, uint32_t *kept) {
    hew_was was = hew_here();
    struct hew_spare *mine[256] = {0}, **spares = hew_spares;
    struct hew_job *jobs = hew_jobs;
    size_t njobs = hew_njobs, maxjobs = hew_maxjobs, jobsize = hew_jobsize;
    int64_t until = atomic_load_explicit(&hew_due, memory_order_relaxed);
    jmp_buf edge, *outer = hew_edge;
#ifdef HEW_HOLDS
    struct hew_held *top = hew_top, *floor_of = hew_floor_of;
    jmp_buf *grace = hew_grace;
    hew_top = hew_floor_of = 0; hew_grace = 0;
#endif
    if (until && (!due || until < due)) due = until;
    hew_at = hew_end = 0; hew_runs = 0;
    hew_spares = mine;
    hew_jobs = 0; hew_njobs = hew_maxjobs = hew_jobsize = 0;
    hew_why = 0;
    hew_edge = &edge;
    atomic_store_explicit(&hew_due, due, memory_order_relaxed);
    if (!_setjmp(edge)) f(a);
    const char *why = hew_why;
    hew_why = 0;
    hew_edge = outer;
#ifdef HEW_HOLDS
    hew_top = top; hew_floor_of = floor_of; hew_grace = grace;
#endif
    atomic_store_explicit(&hew_due, until, memory_order_relaxed);
    if (hew_jobs) hew_give(hew_jobs, hew_jobsize / HEW_CHUNK);
    if (kept) *kept = why ? 0 : hew_runs;
    if (!kept || why) hew_back((hew_was){0});
    hew_at = was.at; hew_end = was.end; hew_runs = was.runs;
    hew_spares = spares;
    hew_jobs = jobs; hew_njobs = njobs; hew_maxjobs = maxjobs; hew_jobsize = jobsize;
    return why;
}

// A `together`: some calls, each a task. Whoever began it runs them too, and only
// its own, so that one inside another always has somebody to run it.
struct hew_call { void (*f)(void *); void *a; bool keeps; uint32_t kept, last;
                  const char *why; };
struct hew_group { struct hew_group *next; struct hew_call *of; int n, begun, done;
                   int64_t due; };
static struct hew_group *hew_groups;     // those with some not begun
static pthread_mutex_t hew_work = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t hew_begun = PTHREAD_COND_INITIALIZER,
                      hew_ended = PTHREAD_COND_INITIALIZER;
// One of them, with the lock held before and after but not while it runs.
static void hew_begin(struct hew_group *g) {
    struct hew_call *c = &g->of[g->begun++];
    int64_t due = g->due;
    if (g->begun == g->n) {
        struct hew_group **at = &hew_groups;
        while (*at != g) at = &(*at)->next;
        *at = g->next;
    }
    pthread_mutex_unlock(&hew_work);
    c->why = hew_task(c->f, c->a, due, c->keeps ? &c->kept : 0);
    pthread_mutex_lock(&hew_work);
    if (++g->done == g->n) pthread_cond_broadcast(&hew_ended);
}
static void *hew_worker(void *a) {
    hew_stack();
    hew_watch();
    pthread_mutex_lock(&hew_work);
    for (;;) {
        while (!hew_groups) pthread_cond_wait(&hew_begun, &hew_work);
        hew_begin(hew_groups);
    }
    return a;
}
// As many as there are processors to run them, less this one. A container's
// share is what counts, not the machine: over it, all of them are stopped.
static void hew_hire(void) {
    cpu_set_t set;
    long n = sched_getaffinity(0, sizeof set, &set) ? 1 : CPU_COUNT(&set);
    FILE *f = fopen("/sys/fs/cgroup/cpu.max", "r");
    long most, each;
    if (f && fscanf(f, "%ld %ld", &most, &each) == 2 && each > 0
        && (most + each - 1) / each < n) n = (most + each - 1) / each;
    if (f) fclose(f);
    pthread_t t;
    while (--n > 0 && !pthread_create(&t, 0, hew_worker, 0)) pthread_detach(t);
}
// What the answer is in is this task's now.
static void hew_take_in(struct hew_call *c) {
    if (!c->kept) return;
    uint32_t last = c->kept;
    while (hew_pool.runs[last].down) last = hew_pool.runs[last].down;
    hew_pool.runs[last].down = hew_runs;
    if (hew_runs) hew_pool.runs[hew_runs].up = last;
    hew_runs = c->kept;
    c->last = last;
}
// Run `c` here, for so long. False if that was too long: only its own time, and
// nothing else that went wrong, is for whoever asked to answer for.
__attribute__((unused, noinline)) static bool hew_within(
        struct hew_call *c, int64_t ms) {
    int64_t until = atomic_load(&hew_due);
    hew_watch();
    c->why = hew_task(c->f, c->a, hew_now_ns() + ms * 1000000,
                      c->keeps ? &c->kept : 0);
    if (!c->why) { hew_take_in(c); return true; }
    if (strncmp(c->why, "interrupted", 11) || (until && hew_now_ns() >= until))
        hew_die(c->why);
    return false;
}
__attribute__((unused, noinline)) static void hew_together(
        struct hew_call *of, int n) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, hew_hire);
    struct hew_group g = { .of = of, .n = n, .due = atomic_load(&hew_due) };
    pthread_mutex_lock(&hew_work);
    g.next = hew_groups;
    hew_groups = &g;
    pthread_cond_broadcast(&hew_begun);
    while (g.begun < n) hew_begin(&g);
    while (g.done < n) pthread_cond_wait(&hew_ended, &hew_work);
    pthread_mutex_unlock(&hew_work);
    // What answers are in is this task's now, whatever comes next.
    bool out = false;
    for (int i = 0; i < n; i++) {
        out |= of[i].why != 0;
        hew_take_in(&of[i]);
    }
    // The deadline was this task's as well, and no `else` may have it.
    if (out && g.due && hew_now_ns() >= g.due) hew_interrupted();
}
// Its answer has been copied.
__attribute__((unused)) static void hew_let_go(struct hew_call *c) {
    for (uint32_t i = c->kept, last = c->last, down; i; i = i == last ? 0 : down) {
        down = hew_pool.runs[i].down;
        hew_give_run(hew_pool.base + (size_t)(i - 1) * HEW_CHUNK);
    }
}
#endif

#ifdef HEW_SERVES
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/socket.h>
// Wait for the other end. False if the deadline came first.
static bool hew_wait(int fd, short what) {
    for (;;) {
        int64_t due = atomic_load(&hew_due), left = due ? due - hew_now_ns() : 0;
        if (due && left <= 0) return false;
        struct pollfd p = { .fd = fd, .events = what };
        struct timespec t = {left / 1000000000, left % 1000000000};
        if (ppoll(&p, 1, due ? &t : 0, 0) > 0) return true;
    }
}
__attribute__((noreturn, cold)) static void hew_waited(void) {
    hew_die("interrupted: the deadline passed waiting for the other end");
}
__attribute__((unused)) static uint32_t hew_hear(int fd, void *to, uint32_t max) {
    for (;;) {
        ssize_t n = recv(fd, to, max, MSG_DONTWAIT);
        if (n >= 0) return (uint32_t)n;
        if (errno == EAGAIN || errno == EWOULDBLOCK) { if (!hew_wait(fd, POLLIN)) hew_waited(); }
        else if (errno != EINTR) return 0;
    }
}
__attribute__((unused)) static bool hew_tell_all(int fd, const char *from, uint32_t n) {
    HEW_DID();
    while (n) {
        ssize_t k = send(fd, from, n, MSG_DONTWAIT | MSG_NOSIGNAL);
        if (k >= 0) { from += k; n -= (uint32_t)k; }
        else if (errno == EAGAIN || errno == EWOULDBLOCK) { if (!hew_wait(fd, POLLOUT)) hew_waited(); }
        else if (errno != EINTR) return false;
    }
    return true;
}
__attribute__((unused)) static uint32_t hew_receive(void *to, uint32_t max) {
    if (hew_visitor < 0) hew_die("nobody has connected to this");
    return hew_hear(hew_visitor, to, max);
}
__attribute__((unused)) static bool hew_send(const char *from, uint32_t n) {
    if (hew_visitor < 0) hew_die("nobody has connected to this");
    return hew_tell_all(hew_visitor, from, n);
}
// One more than the descriptor, or 0.
__attribute__((unused)) static uint32_t hew_dial(uint32_t address, uint16_t port) {
    struct sockaddr_in at = { .sin_family = AF_INET, .sin_port = htons(port),
                              .sin_addr.s_addr = htonl(address) };
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0), one = 1, bad = 0;
    socklen_t l = sizeof bad;
    HEW_DID();
    if (fd < 0) return 0;
    if (connect(fd, (void *)&at, sizeof at)) {
        bad = errno;
        if (bad == EINPROGRESS || bad == EINTR) {
            // Nobody has this yet, so nobody else would close it.
            if (!hew_wait(fd, POLLOUT)) { close(fd); hew_waited(); }
            if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &bad, &l)) bad = errno;
        }
    }
    if (bad) { close(fd); return 0; }
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    return (uint32_t)fd + 1;
}
// Those who have connected and wait for somebody to serve them. There are two of
// these: one for requests, and one for those there is no room for, so that saying
// so to somebody slow holds up nobody but the others like them.
#define HEW_QUEUE 256
#define HEW_TURN_MS 100
struct hew_visit { int fd; uint32_t id; int64_t at; };
struct hew_line { pthread_mutex_t lock; pthread_cond_t some; struct hew_visit of[HEW_QUEUE];
                  uint32_t in, out; bool ended; };
struct hew_server { struct hew_line come, turned; int64_t ms; size_t door;
                    _Atomic bool full;                  // shut, until there is a tenth free
                    void (*f)(void *), (*no)(void *); void *a, *b; };
static bool hew_line_up(struct hew_line *l, struct hew_visit v) {
    pthread_mutex_lock(&l->lock);
    bool room = l->in - l->out < HEW_QUEUE;
    if (room) { l->of[l->in++ % HEW_QUEUE] = v; pthread_cond_signal(&l->some); }
    pthread_mutex_unlock(&l->lock);
    return room;
}
static bool hew_next_visit(struct hew_line *l, struct hew_visit *v) {
    pthread_mutex_lock(&l->lock);
    while (l->in == l->out && !l->ended) pthread_cond_wait(&l->some, &l->lock);
    bool any = l->in != l->out;
    if (any) *v = l->of[l->out++ % HEW_QUEUE];
    pthread_mutex_unlock(&l->lock);
    return any;
}
static void hew_shut_line(struct hew_line *l) {
    pthread_mutex_lock(&l->lock);
    l->ended = true;
    pthread_cond_broadcast(&l->some);
    pthread_mutex_unlock(&l->lock);
}
// The other end has said all it will, or is not being listened to. Closing with
// something unread would throw away what was last sent.
static void hew_part(int fd) {
    char some[4096];
    shutdown(fd, SHUT_WR);
    for (int i = 0; i < 64 && recv(fd, some, sizeof some, MSG_DONTWAIT) > 0; i++) ;
    close(fd);
}
static void hew_turn_away(struct hew_server *s, struct hew_visit v) {
    if (!hew_line_up(&s->turned, v)) close(v.fd);
}
static const char *hew_receive_one(struct hew_visit v, void (*f)(void *), void *a, int64_t due) {
    hew_visitor = v.fd; hew_visit = v.id; hew_did = false;
    const char *why = hew_task(f, a, due, 0);
    atomic_store(&hew_stop, 0);
    hew_visitor = -1;
    return why;
}
static void *hew_serving(void *p) {
    struct hew_server *s = p;
    struct hew_visit v;
    hew_stack();
    hew_watch();
    while (hew_next_visit(&s->come, &v)) {
        const char *why = hew_receive_one(v, s->f, s->a, v.at + s->ms * 1000000);
        if (why && !strcmp(why, "out of memory")) atomic_store(&s->full, true);
        if (why) fprintf(stderr, "request %u: %s\n", v.id, why);
        // Nothing was done, so to be told to try again is the truth. If anything
        // was, nobody knows how much, and it is not said that nothing was.
        if (why && !hew_did) hew_turn_away(s, v); else hew_part(v.fd);
    }
    return 0;
}
static void *hew_turning(void *p) {
    struct hew_server *s = p;
    struct hew_visit v;
    hew_stack();
    hew_watch();
    while (hew_next_visit(&s->turned, &v)) {
        const char *why = hew_receive_one(v, s->no, s->b, hew_now_ns() + HEW_TURN_MS * 1000000ll);
        if (why) fprintf(stderr, "request %u, turned away: %s\n", v.id, why);
        hew_part(v.fd);
    }
    return 0;
}
static int hew_told[2];                     // written to when this is to stop
static void hew_tell(int s) { int e = errno; (void)!write(hew_told[1], &s, 1); errno = e; }
static int64_t hew_setting(const char *name, int64_t or, int64_t most) {
    const char *e = getenv(name);
    int64_t n = e ? atoll(e) : or;
    if (n < 1 || n > most) { fprintf(stderr, "%s: ", name); hew_die("not a number that it can be"); }
    return n;
}
// Until it is told to stop, a task for each that connects. Then nobody new, and
// it goes on when those that it has are served.
__attribute__((noinline)) static void hew_serve(uint16_t port,
        void (*f)(void *), void *a, void (*no)(void *), void *b) {
    static pthread_mutex_t only = PTHREAD_MUTEX_INITIALIZER;
    if (pthread_mutex_trylock(&only)) hew_die("this is already serving");
    int n = (int)hew_setting("HEW_WORKERS", 400, 10000), one = 1;
    struct hew_server *s = calloc(1, sizeof *s);
    pthread_t *t = calloc((size_t)n + 1, sizeof *t);
    if (!s || !t) hew_die("out of memory");
    s->ms = hew_setting("HEW_REQUEST_MS", 10000, 1000000000);
    s->f = f; s->a = a; s->no = no; s->b = b;
    struct hew_line *ls[] = { &s->come, &s->turned };
    for (int i = 0; i < 2; i++) {
        pthread_mutex_init(&ls[i]->lock, 0);
        pthread_cond_init(&ls[i]->some, 0);
    }
    // This machine alone, unless somebody says otherwise.
    const char *on = getenv("HEW_LISTEN");
    struct sockaddr_in at = { .sin_family = AF_INET, .sin_port = htons(port) };
    if (inet_pton(AF_INET, on ? on : "127.0.0.1", &at.sin_addr) != 1)
        hew_die("HEW_LISTEN is not an address");
    int door = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    socklen_t l = sizeof at;
    if (door < 0 || setsockopt(door, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one)
        || bind(door, (void *)&at, l) || listen(door, 1024)
        || getsockname(door, (void *)&at, &l) || pipe(hew_told)) {
        if (door >= 0) close(door);
        hew_die("cannot listen on that port");
    }
    struct sigaction tell = { .sa_handler = hew_tell }, was[2];
    sigaction(SIGTERM, &tell, &was[0]);
    sigaction(SIGINT, &tell, &was[1]);
    pthread_attr_t size;
    pthread_attr_init(&size);
    pthread_attr_setstacksize(&size, 1 << 20);
    int up = 0;
    if (!pthread_create(&t[0], &size, hew_turning, s))
        for (up = 1; up <= n && !pthread_create(&t[up], &size, hew_serving, s); up++) ;
    pthread_attr_destroy(&size);
    // A tenth of what is left when all that was to be made ready has been.
    s->door = hew_pool.left / 10;
    const char *why = up > n ? 0 : "cannot start as many threads as HEW_WORKERS";
    if (!why) fprintf(stderr, "listening on %s:%u\n", on ? on : "127.0.0.1", ntohs(at.sin_port));
    for (uint32_t id = 1; !why; ) {
        int64_t due = atomic_load(&hew_due), left = due ? due - hew_now_ns() : 0;
        if (due && left <= 0) break;
        struct pollfd p[2] = { { .fd = door, .events = POLLIN }, { .fd = hew_told[0], .events = POLLIN } };
        struct timespec wait = {left / 1000000000, left % 1000000000};
        if (ppoll(p, 2, due ? &wait : 0, 0) <= 0) continue;
        if (p[1].revents) break;
        int fd = accept4(door, 0, 0, SOCK_CLOEXEC);
        if (fd < 0) {
            // Out of descriptors, and those that have them will give them back.
            if (errno == EMFILE || errno == ENFILE || errno == ENOBUFS || errno == ENOMEM)
                nanosleep(&(struct timespec){0, 1000000}, 0);
            continue;
        }
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        struct hew_visit v = { fd, id++, hew_now_ns() };
        if (atomic_load(&s->full) && hew_pool.left >= s->door) atomic_store(&s->full, false);
        if (atomic_load(&s->full) || !hew_line_up(&s->come, v)) hew_turn_away(s, v);
    }
    close(door);
    sigaction(SIGTERM, &was[0], 0);         // told twice, it stops at once
    sigaction(SIGINT, &was[1], 0);
    hew_shut_line(&s->come);
    for (int i = 1; i < up; i++) pthread_join(t[i], 0);
    hew_shut_line(&s->turned);
    if (up) pthread_join(t[0], 0);
    close(hew_told[0]); close(hew_told[1]);
    free(t); free(s);
    pthread_mutex_unlock(&only);
    if (why) hew_die(why);
    HEW_SAFEPOINT();
    int64_t due = atomic_load(&hew_due);
    if (due && hew_now_ns() >= due) hew_interrupted();
}
#endif
"""

# `free` and `copy` of a type that can contain itself, from `drop` and `dup`,
# which put off anything that could go deeper. The copy is finished before
# what it replaces is freed: either may be part of the other.
COPIED = """
static void NAME_copy(NAME *a, const NAME *b) {
    if (a == b) return;
    NAME t = {0};
    size_t from = hew_njobs;
    NAME_dup(&t, b);
    hew_finish(from);
    NAME_free(a);
    *a = t;
}"""
DRAINED = """
static inline void NAME_free(NAME *a) {
    size_t from = hew_njobs;
    NAME_drop(a);
    hew_finish(from);
}""" + COPIED


# What `std/` declares and does not define.
HOST = {
    "io.read": r"""static uint32_t NAME(T0 *restrict a, uint32_t max) {
    T0_room(a, a->len + max);
    ssize_t n;
    do n = read(0, a->at + a->len, max < 1u << 30 ? max : 1u << 30);
    while (n < 0 && errno == EINTR && !hew_stop);
    if (n < 0) hew_die("cannot read standard input");
    a->len += (uint32_t)n;
    return (uint32_t)n;
}""",
    "net.receive": r"""static uint32_t NAME(T0 *restrict s, T1 *restrict a, uint32_t max) {
    (void)s;
    // As much as is likely to have come: it is not known, and `max` may be all.
    if (max > 1u << 16) max = 1u << 16;
    T1_room(a, a->len + max);
    uint32_t n = hew_receive(a->at + a->len, max);
    a->len += n;
    return n;
}""",
    "net.send": r"""static bool NAME(T0 *restrict s, const T1 *a, uint32_t from,
        uint32_t to) {
    (void)s;
    return hew_send((const char *)a->at + from, to - from);
}""",
    "net.raw_dial": """static uint32_t NAME(uint32_t address, uint16_t port) {
    return hew_dial(address, port);
}""",
    "net.raw_hang_up": """static bool NAME(uint32_t id) {
    if (id) close((int)id - 1);
    return true;
}""",
    "net.hear": r"""static uint32_t NAME(T0 *restrict c, T1 *restrict a, uint32_t max) {
    if (!c->m_up) return 0;
    if (max > 1u << 16) max = 1u << 16;
    T1_room(a, a->len + max);
    uint32_t n = hew_hear((int)c->m_id - 1, a->at + a->len, max);
    a->len += n;
    c->m_up = n > 0;
    return n;
}""",
    "net.tell": r"""static bool NAME(T0 *restrict c, const T1 *a, uint32_t from,
        uint32_t to) {
    if (c->m_up)
        c->m_up = hew_tell_all((int)c->m_id - 1, (const char *)a->at + from, to - from);
    return c->m_up;
}""",
    "file.raw_open": r"""static uint32_t NAME(const T0 *a) {
    char path[4096];
    HEW_DID();
    if (!a->len || a->len >= sizeof path || memchr(a->at, 0, a->len)) return 0;
    memcpy(path, a->at, a->len);
    path[a->len] = 0;
    return (uint32_t)(open(path, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0600) + 1);
}""",
    "file.raw_shut": """static bool NAME(uint32_t id) {
    return !id || !close((int)id - 1);
}""",
    "file.add": r"""static bool NAME(T0 *restrict f, const T1 *a, uint32_t from,
        uint32_t to) {
    HEW_DID();
    while (f->m_up && from < to) {
        ssize_t n = write((int)f->m_id - 1, a->at + from, to - from);
        if (n > 0) from += (uint32_t)n;
        else if (n == 0 || errno != EINTR) f->m_up = false;
    }
    return f->m_up;
}""",
    "file.sync": r"""static bool NAME(T0 *restrict f) {
    HEW_DID();
    // One that failed may have dropped what it had, so the next would lie.
    if (f->m_up && fdatasync((int)f->m_id - 1)) f->m_up = false;
    return f->m_up;
}""",
    "file.raw_read_open": r"""static RET NAME(const T0 *a) {
    char path[4096];
    RET r = {0};
    struct stat st;
    if (!a->len || a->len >= sizeof path || memchr(a->at, 0, a->len)) return r;
    memcpy(path, a->at, a->len);
    path[a->len] = 0;
    // Not to wait for whoever writes to a pipe.
    int fd = open(path, O_RDONLY | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) return r;
    if (fstat(fd, &st) || !S_ISREG(st.st_mode)) { close(fd); return r; }
    r.m_id = (uint32_t)fd + 1;
    r.m_size = (uint64_t)st.st_size;
    return r;
}""",
    "file.raw_read_shut": """static bool NAME(uint32_t id) {
    return !id || !close((int)id - 1);
}""",
    "file.read_at": r"""static uint32_t NAME(T0 *restrict f, uint64_t at, T2 *restrict a,
        uint32_t max) {
    uint64_t want = at < f->m_size ? f->m_size - at : 0;
    if (want > max) want = max;
    uint32_t got = 0;
    if (!f->m_up || !want) return 0;
    T2_room(a, a->len + (uint32_t)want);
    while (got < want) {
        ssize_t n = pread((int)f->m_id - 1, a->at + a->len, want - got,
                          (off_t)(at + got));
        if (n > 0) { a->len += (uint32_t)n; got += (uint32_t)n; }
        else if (n == 0) break;
        // After some were read it is still `up`: the next will meet this.
        else if (errno != EINTR) { if (!got) f->m_up = false; break; }
    }
    return got;
}""",
    "io.write": r"""static bool NAME(const T0 *a, uint32_t from, uint32_t to) {
    HEW_DID();
    while (from < to) {
        ssize_t n = write(1, a->at + from, to - from);
        if (n < 0 && errno == EINTR && !hew_stop) continue;
        if (n < 0) hew_die("cannot write standard output");
        from += (uint32_t)n;
    }
    return true;
}""",
    "screen.open": """static RET NAME(uint32_t w, uint32_t h, bool shown) {
    hew_screen_open(w, h, shown);
    return (RET){ .m_width = w, .m_height = h };
}""",
    "screen.close": """static bool NAME(T0 s) {
    (void)s;
    hew_screen_close();
    return true;
}""",
    "screen.program": """static bool NAME(T0 *restrict s, const T1 *a,
        uint32_t vertex, uint32_t fragment, uint32_t end) {
    hew_screen_program((const char *)a->at, vertex, fragment, end);
    s->m_programs++;
    return true;
}""",
    "screen.memory": """static bool NAME(T0 *restrict s, const T1 *a) {
    hew_screen_memory(a->at, a->len);
    s->m_bytes = a->len;
    return true;
}""",
    "screen.patch": """static bool NAME(T0 *restrict s, uint32_t at, const T2 *a) {
    (void)s;
    _Static_assert(sizeof *a->at == 1, "bytes");
    hew_screen_patch(at, (const uint8_t *)a->at, a->len);
    return true;
}""",
    "screen.view": """static bool NAME(T0 *restrict s, const T1 *a) {
    (void)s;
    hew_screen_view((const GLint *)a->at);
    return true;
}""",
    "screen.corners": """static bool NAME(T0 *restrict s, const T1 *a) {
    _Static_assert(sizeof *a->at == 64, "sixteen numbers");
    hew_screen_corners(a->at, a->len);
    s->m_corners = a->len;
    return true;
}""",
    "screen.clear": """static bool NAME(T0 *restrict s) {
    (void)s;
    hew_screen_clear();
    return true;
}""",
    "screen.draw": """static bool NAME(T0 *restrict s, uint32_t from,
        uint32_t to, uint32_t how) {
    (void)s;
    hew_screen_draw(from, to, how);
    return true;
}""",
    "screen.pixels": """static bool NAME(T0 *restrict s, uint32_t w, uint32_t h,
        T3 *restrict a) {
    (void)s;
    uint32_t n = w * h;
    T3_room(a, a->len + n);
    hew_screen_pixels(w, h, a->at + a->len);
    a->len += n;
    return true;
}""",
    "screen.show": """static bool NAME(T0 *restrict s) {
    (void)s;
    hew_screen_show();
    return true;
}""",
    "screen.event": """static RET NAME(T0 *restrict s) {
    (void)s;
    RET e = {0};
    e.m_kind = hew_screen_event(&e.m_code, &e.m_by);
    return e;
}""",
    "screen.now": """static uint32_t NAME(T0 *restrict s) {
    (void)s;
    return hew_screen_now();
}""",
    "sound.speaker": """static RET NAME(uint32_t rate) {
    hew_sound_open(rate);
    return (RET){ .m_rate = rate };
}""",
    "sound.silence": """static bool NAME(T0 s) {
    (void)s;
    hew_sound_close();
    return true;
}""",
    "sound.ahead": """static uint32_t NAME(T0 *restrict s) {
    (void)s;
    return hew_sound_ahead();
}""",
    "sound.queue": """static bool NAME(T0 *restrict s, const T1 *a) {
    (void)s;
    _Static_assert(sizeof *a->at == 1, "bytes");
    hew_sound_queue(a->at, a->len);
    return true;
}""",
    "canvas.open": """static RET NAME(uint32_t w, uint32_t h, bool shown) {
    hew_canvas_open(w, h, shown);
    return (RET){ .m_width = w, .m_height = h };
}""",
    "canvas.close": """static bool NAME(const T0 *c) {
    (void)c;
    hew_canvas_close();
    return true;
}""",
    "canvas.program": """static uint32_t NAME(T0 *restrict c, const T1 *a,
        uint32_t from, uint32_t middle, uint32_t to) {
    hew_canvas_program((const char *)a->at, from, middle, to);
    return c->m_kept.m_programs++;
}""",
    # What the card was given is written down in the `Canvas` as it is given.
    "canvas.texture": """static uint32_t NAME(T0 *restrict c, T1 t, bool repeats,
        bool smooth) {
    hew_canvas_texture(t.m_width, t.m_height, t.m_levels, t.m_form.tag, t.m_cube,
        repeats, smooth);
    uint32_t n = c->m_kept.m_textures.len;
    if (n == c->m_kept.m_textures.cap)    // `hew_grow` doubles each time
        c->m_kept.m_textures.at = hew_grow(c->m_kept.m_textures.at,
            &c->m_kept.m_textures.cap, n + 1, sizeof t, 0);
    c->m_kept.m_textures.at[n] = t;
    c->m_kept.m_textures.len = n + 1;
    return n;
}""",
    "canvas.send": """static bool NAME(T0 *restrict c, uint32_t t, uint32_t face,
        uint32_t level, uint32_t across, uint32_t side, const T6 *a, uint32_t at) {
    (void)c;
    _Static_assert(sizeof *a->at == 1, "bytes");
    hew_canvas_send(t, face, level, across, side, (const char *)a->at + at);
    return true;
}""",
    "canvas.grab": """static bool NAME(T0 *restrict c, uint32_t t) {
    hew_canvas_grab(t, c->m_kept.m_textures.at[t].m_width,
        c->m_kept.m_textures.at[t].m_height);
    return true;
}""",
    "canvas.mesh": """static uint32_t NAME(T0 *restrict c, const T1 *a, const T2 *b) {
    _Static_assert(sizeof *a->at == 64 && sizeof *b->at == 4, "as GL is told");
    hew_canvas_mesh(a->at, a->len, b->at, b->len);
    uint32_t n = c->m_kept.m_meshes.len;
    if (n == c->m_kept.m_meshes.cap)    // `hew_grow` doubles each time
        c->m_kept.m_meshes.at = hew_grow(c->m_kept.m_meshes.at,
            &c->m_kept.m_meshes.cap, n + 1, sizeof *c->m_kept.m_meshes.at, 0);
    c->m_kept.m_meshes.at[n].m_corners = a->len;
    c->m_kept.m_meshes.at[n].m_indices = b->len;
    c->m_kept.m_meshes.len = n + 1;
    return n;
}""",
    "canvas.move": """static bool NAME(T0 *restrict c, uint32_t m, const T2 *a) {
    (void)c;
    _Static_assert(sizeof *a->at == 64, "as GL is told");
    hew_canvas_move(m, a->at, a->len);
    return true;
}""",
    "canvas.remake": """static bool NAME(T0 *restrict c, uint32_t m, const T2 *a,
        const T3 *b) {
    _Static_assert(sizeof *a->at == 64 && sizeof *b->at == 4, "as GL is told");
    hew_canvas_remake(m, a->at, a->len, b->at, b->len);
    c->m_kept.m_meshes.at[m].m_corners = a->len;
    c->m_kept.m_meshes.at[m].m_indices = b->len;
    return true;
}""",
    "canvas.clear": """static bool NAME(T0 *restrict c, bool picture, bool depth,
        bool stencil) {
    (void)c;
    hew_canvas_clear(picture, depth, stencil);
    return true;
}""",
    "canvas.draw": """static bool NAME(T0 *restrict c, uint32_t m, uint32_t from,
        uint32_t to, uint32_t with, T5 k, const T6 *v, const T7 *t) {
    (void)c;
    _Static_assert(sizeof *v->at == 4 && sizeof *t->at == 4, "as GL is told");
    struct hew_canvas_look look = { k.m_source.tag, k.m_under.tag, k.m_depth.tag,
        k.m_sides.tag, k.m_stencil.tag, k.m_paints, k.m_paints_alpha, k.m_hides,
        k.m_nudge, k.m_nudge_slope, k.m_left, k.m_top, k.m_across, k.m_down };
    hew_canvas_draw(m, from, to, with, &look, (const float *)v->at, v->len,
        (const uint32_t *)t->at, t->len);
    return true;
}""",
    "canvas.show": """static bool NAME(T0 *restrict c) {
    (void)c;
    hew_canvas_show();
    return true;
}""",
    "canvas.pixels": """static bool NAME(T0 *restrict c, uint32_t w, uint32_t h,
        T3 *restrict a) {
    (void)c;
    uint32_t n = w * h * 4;
    if (!n) return true;
    _Static_assert(sizeof *a->at == 1, "bytes");
    T3_room(a, a->len + n);
    hew_canvas_pixels(w, h, a->at + a->len);
    a->len += n;
    return true;
}""",
    "canvas.event": """static RET NAME(T0 *restrict c) {
    (void)c;
    RET e = {0};
    e.m_kind = hew_canvas_event(&e.m_code, &e.m_by);
    return e;
}""",
    "canvas.capture": """static bool NAME(T0 *restrict c, bool held) {
    (void)c;
    hew_canvas_capture(held);
    return true;
}""",
    "canvas.now": """static uint32_t NAME(T0 *restrict c) {
    (void)c;
    return hew_canvas_now();
}""",
}

# The modules of `std/` that are C as well, and what each is linked with.
LINK = {"canvas": ["-lSDL2", "-lGL"], "screen": ["-lSDL2", "-lGL"],
        "sound": ["-lSDL2"]}


def library(lib):
    with open(os.path.join(STD, lib + ".c")) as f:
        return f.read()


def compile_c(path, entry, every=False):
    """The C for `entry`, or Refused. `every` keeps all that `entry` calls as
       it was written, for a rig whose own C is to call it too."""
    decls, checker = program(path)
    if checker.errors:
        raise Refused("\n".join(checker.errors))
    for t in endless(checker):
        raise Refused(f"{at(path, checker.types[t].line)}: cannot compile "
                      f"{t}, a type with no finite value")
    from hew import unproved
    bad = unproved(path, checker)
    if bad:
        raise Refused("not proved, so not compiled:\n  " + "\n  ".join(bad))
    return emit(decls, checker, path, entry, every)


def endless(checker):
    """The types no finite value has: every way to build one needs another."""
    tc, types, built = TypeChecker(checker), checker.types, set()

    def buildable(t):
        t = underlying(strip(t), types)
        return not isinstance(t, Named) or t.name in built
    while True:
        more = {n for n, d in types.items() if n not in built and (
            any(all(map(buildable, tc.variant_payload[vn]))
                for vn, _ in d.variants) if d.kind == "sum" else
            all(buildable(tc.field_ty[(n, f.name)]) for f in d.fields))}
        if not more:
            return sorted(set(types) - built)
        built |= more


def emit(decls, checker, path, entry, every=False):
    """The C, with no question asked about proof. Only `compile_c` and the
       fuzzer, which has another way to know, may call this."""
    if not every:
        decls, checker = prune(decls, checker, path, entry)
        decls, checker = parts(decls, checker, path)
    em = Emitter(decls, checker, path)
    main_c = em.main(entry)
    out = "\n".join(["// Generated by hewc from "
                      + os.path.basename(path) + ". Do not edit.",
                      "#define HEW_TASKS" if em.tasks or em.asks or em.talks
                      else "",
                      "#define HEW_SERVES" if em.serves or em.talks else "",
                      "#define HEW_HOLDS" if em.holding else "",
                      "#define _GNU_SOURCE" + RUNTIME + DEEP if em.deep
                      else RUNTIME, *map(library, em.libs),
                      "\n".join(em.struct_c),
                      "\n".join(em.protos), "", "\n\n".join(em.fn_c + em.end_c), "",
                      main_c, ""])
    # Whoever is lent a value is not alone in looking at it: what discharges it
    # does too, from wherever the borrower ended.
    return re.sub(r"\brestrict\b ?", "", out) if em.holding else out


def build(path, entry, out, flags=()):
    src = compile_c(path, entry)
    if out.endswith(".c"):
        with open(out, "w") as f:
            f.write(src)
        return
    links = [x for lib in LINK if library(lib) in src for x in LINK[lib]]
    r = subprocess.run(CC + list(flags) + ["-x", "c", "-", "-o", out, "-lm"] + links,
                       input=src, text=True, capture_output=True)
    if r.returncode:
        raise Refused(f"the C compiler rejected the output, which is a bug "
                      f"in hewc:\n{r.stderr}")


def main(argv):
    if len(argv) < 4 or any(not x.startswith("-D") for x in argv[4:]):
        print(__doc__)
        return 2
    try:
        build(*argv[1:4], argv[4:])
    except (Refused, ModuleError) as e:
        print(f"error: {e}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
