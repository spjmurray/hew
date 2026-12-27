"""hew — what a program works out and never uses.

    decls, checker = prune(decls, checker, path, entry)

A proof can need a program to say more than anyone will read: which place each
item of a sorted list came from, or whose turn each slot is. Clauses read that,
and a clause is not code, so once it is proved nothing does. This leaves out
every field, variable, parameter, result and call that cannot reach what the
program is seen to do: what it writes, what its entry function gives back, and
which way it goes on the way there.

It runs after the proof, on what was proved, and changes nothing that the proof
or the interpreter is shown. It starts from nothing being wanted and adds what is.
What it has no rule for it does not guess at: the program is left whole.
"""
import copy

from hewast import (Assign, Bin, Block, Call, FieldGet, FnDecl, If, Index, Let,
                    Lit, Match, Name, Range, RecordLit, Return, TypeDecl,
                    TypeRef, Un, UseDecl, While)
from hewtype import App, Named, Ref

BOOL = "bool"
# Built in, and does something to what it is given.
WRITES = {"make_room"}


class Whole(Exception):
    """There is something here with no rule. Leave the program as it is."""


def walk(n):
    if isinstance(n, (list, tuple)):
        for x in n:
            yield from walk(x)
    elif hasattr(n, "__dataclass_fields__"):
        yield n
        for f in n.__dataclass_fields__:
            # A clause is not code.
            if not (isinstance(n, While) and f in ("invariants", "decreases")):
                yield from walk(getattr(n, f))


def base(t):
    while isinstance(t, Ref):
        t = t.inner
    return t


def exactly(w):
    """[(name, how many)] for each `len(name) == how many` that `w` says."""
    if isinstance(w, Bin) and w.op == "&&":
        return exactly(w.l) + exactly(w.r)
    if isinstance(w, Bin) and w.op == "==":
        for a, b in ((w.l, w.r), (w.r, w.l)):
            if isinstance(a, Call) and isinstance(a.fn, Name) \
                    and a.fn.id == "len" and isinstance(b, Lit) \
                    and type(b.value) is int:
                x = a.args[0]
                if isinstance(x, FieldGet) and isinstance(x.obj, Name) \
                        and x.obj.id == "this":
                    return [(x.name, b.value)]
                if isinstance(x, Name):
                    return [(x.id, b.value)]
    return []


class Wanted:
    """Which nodes are wanted. A node is a variable `(fn, name)`, a field
       `(".", type, field)`, a result `("result", fn)`, that a function runs at
       all `("runs", fn)`, or None for what nobody asked for."""

    def __init__(self, decls, checker, entry):
        self.c, self.tc, self.entry = checker, checker.tc, entry
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        self.types = checker.types
        self.edges, self.all_of = {}, set()
        self.reached, todo = set(), [entry]
        while todo:
            f = todo.pop()
            if f not in self.reached:
                self.reached.add(f)
                todo += [n.fn.id for n in walk(self.fns[f].body)
                         if isinstance(n, Call) and isinstance(n.fn, Name)
                         and n.fn.id in self.fns]
        self.refuse_what_has_no_rule()
        self.lent = {g: self.lends(g) for g in self.fns}
        self.does = self.effects()
        for f in self.reached:
            fn = self.fns[f]
            if fn.body is not None:
                self.fn, self.runs = f, ("runs", f)
                self.see(fn.body, ("result", f))
        start = [("runs", entry), ("result", entry)]
        start += [(entry, p.name) for p in self.fns[entry].params]
        params, ret = self.tc.fn_sig[entry]
        for t in (*params, ret):
            self.whole(t)
        for t in self.all_of:
            start += [(".", t, f.name) for f in self.types[t].fields]
        self.live = set()
        while start:
            n = start.pop()
            if n is not None and n not in self.live:
                self.live.add(n)
                start += self.edges.get(n, ())

    def refuse_what_has_no_rule(self):
        for t in self.types.values():
            if t.linear:
                raise Whole(f"{t.name} is linear")
        for f in self.reached:
            fn = self.fns[f]
            if fn.fails:
                raise Whole(f"{f} can fail")
            for n in walk(fn.body):
                if not isinstance(n, (
                        Assign, Bin, Block, Call, FieldGet, If, Index, Let, Lit,
                        Match, Name, Range, RecordLit, Return, TypeRef, Un,
                        While)) or isinstance(n, Let) and n.handler is not None:
                    raise Whole(f"{f} has a {type(n).__name__}")

    def lends(self, f):
        """Which parameters of `f` it may write for its caller."""
        return [p.ty.name.startswith("&mut") for p in self.fns[f].params]

    def effects(self):
        """The functions that do something besides giving a result and writing
           what they are lent."""
        out, more = {f for f in self.reached if self.fns[f].body is None}, True
        while more:
            more = {f for f in self.reached - out if any(
                isinstance(n, Call) and (
                    not isinstance(n.fn, Name) or n.fn.id in out)
                for n in walk(self.fns[f].body))}
            out |= more
        return out

    def acts(self, n):
        """Might working out `n` be for more than its value?"""
        return any(isinstance(x, (Assign, While, Let, Return)) or
                   isinstance(x, Call) and (
                       not isinstance(x.fn, Name) or x.fn.id in WRITES or
                       x.fn.id in self.fns and (x.fn.id in self.does
                                                or any(self.lent[x.fn.id])))
                   for x in walk(n))

    def type_of(self, n):
        t = self.tc.found.get(id(n))
        if t is None:
            raise Whole("a type that is not known")
        return base(t)

    def whole(self, t):
        """Every field of `t`, and of all that is in it."""
        t = base(t)
        if isinstance(t, App):
            for a in t.args:
                self.whole(a)
        elif isinstance(t, Named) and t.name in self.types \
                and t.name not in self.all_of:
            self.all_of.add(t.name)
            d = self.types[t.name]
            for f in d.fields:
                self.whole(self.tc.field_ty[t.name, f.name])
            for v, _ in d.variants:
                for p in self.tc.variant_payload[v]:
                    self.whole(p)

    def maps(self, t):
        """A map looks at the whole of a key."""
        t = base(t)
        if isinstance(t, App):
            if t.name in ("map", "ordered"):
                self.whole(t.args[0])
            for a in t.args:
                self.maps(a)

    def edge(self, a, b):
        if a is not None:
            self.edges.setdefault(a, []).append(b)

    def field(self, n):
        t = self.type_of(n.obj)
        if not isinstance(t, Named) or not (
                t.name in self.types and self.types[t.name].kind == "record"):
            raise Whole(f"a field of {t}")
        return ".", t.name, n.name

    def part(self, n, to):
        """An operand: worked out for `to`, or anyway if it does more."""
        self.see(n, self.runs if self.acts(n) else to)

    def see(self, n, to):
        """`n` is worked out for `to`."""
        if n is None or isinstance(n, (Lit, TypeRef)):
            return
        if id(n) in self.tc.found:
            self.maps(self.tc.found[id(n)])
        if isinstance(n, Name):
            self.edge(to, (self.fn, n.id))
        elif isinstance(n, FieldGet):
            self.edge(to, self.field(n))
            self.part(n.obj, to)
        elif isinstance(n, Index):
            self.part(n.obj, to)
            self.part(n.key, to)
        elif isinstance(n, (Bin, Un, Range)):
            parts = [n.l, n.r] if isinstance(n, Bin) else [n.e] \
                if isinstance(n, Un) else [n.lo, n.hi]
            for x in parts:
                if isinstance(n, Bin) and n.op in ("==", "!=") \
                        and not isinstance(x, Lit):
                    self.whole(self.type_of(x))
                self.part(x, to)
        elif isinstance(n, RecordLit):
            for f, x in n.fields:
                self.part(x, (".", n.ty, f))
                if self.acts(x):
                    self.edge(self.runs, (".", n.ty, f))
        elif isinstance(n, Call):
            self.call(n, to)
        elif isinstance(n, Block):
            for x in n.stmts[:-1]:
                self.see(x, self.runs if not isinstance(x, (
                    Assign, Block, Call, If, Let, Match, Return, While))
                    and self.acts(x) else None)
            for x in n.stmts[-1:]:
                self.see(x, to)
        elif isinstance(n, If):
            self.part(n.cond, self.runs)
            self.see(n.then, to)
            self.see(n.els, to)
        elif isinstance(n, While):
            self.part(n.cond, self.runs)
            self.see(n.body, None)
        elif isinstance(n, Match):
            self.part(n.scrut, self.runs)
            for _, _, body in n.arms:
                self.see(body, to)
        elif isinstance(n, Let):
            self.see(n.value, (self.fn, n.name))
        elif isinstance(n, Return):
            self.see(n.e, ("result", self.fn))
        elif isinstance(n, Assign):
            self.see(n.value, self.written(n.target))
        else:
            raise Whole(type(n).__name__)

    def written(self, t):
        """What a write to the place `t` is for. If that is wanted then so is
           all that says where it is."""
        to = self.innermost(t, self.fn)
        while isinstance(t, (FieldGet, Index)):
            if isinstance(t, FieldGet):
                self.edge(to, self.field(t))
            elif self.acts(t.key):
                raise Whole("a place that takes doing something to find")
            else:
                self.part(t.key, to)
            t = t.obj
        if not isinstance(t, Name):
            raise Whole("a write to what has no name")
        self.edge(to, (self.fn, t.id))
        return to

    def innermost(self, t, fn):
        """What a write to the place `t`, in `fn`, changes."""
        while isinstance(t, Index):
            t = t.obj
        return self.field(t) if isinstance(t, FieldGet) else (fn, t.id)

    def call(self, n, to):
        if not isinstance(n.fn, Name):
            raise Whole("an effect")
        g = n.fn.id
        if g not in self.fns:
            for x in n.args:
                self.part(x, self.runs if g in WRITES else to)
            return
        self.edge(to, ("result", g))
        self.edge(to, ("runs", g))
        if g in self.does:
            self.edge(self.runs, ("runs", g))
        fn = self.fns[g]
        if fn.body is None:
            for t in (*self.tc.fn_sig[g][0], self.tc.fn_sig[g][1]):
                self.whole(t)
        for p, x, lent in zip(fn.params, n.args, self.lent[g]):
            mine = self.runs if fn.body is None else (g, p.name)
            if lent:
                self.edge(self.written(x), (g, p.name))
                self.edge((g, p.name), ("runs", g))
                self.edge((g, p.name), self.innermost(x, self.fn))
                self.edge(mine, self.innermost(x, self.fn))
            else:
                self.part(x, mine)
                if self.acts(x):
                    self.edge(self.runs, mine)


class Pruned:
    """The same functions, without what is not wanted."""

    def __init__(self, w):
        self.w, self.live = w, w.live
        # Before any is changed: which arguments of each function are wanted,
        # and which of them it may write.
        self.keeps = {g: [f.body is None or g == w.entry or
                          (g, p.name) in w.live for p in f.params]
                      for g, f in w.fns.items()}
        self.lent = w.lent

    def stays(self, n):
        """Is this call made, whoever wants its result?"""
        g = n.fn.id
        return g in WRITES or g in self.w.fns and (g in self.w.does or any(
            k and m for k, m in zip(self.keeps[g], self.lent[g])))

    def value(self, n):
        if isinstance(n, Call) and n.fn.id in self.w.fns:
            n.args = [self.value(x) for x, k in
                      zip(n.args, self.keeps[n.fn.id]) if k]
        elif isinstance(n, Call):
            n.args = [self.value(x) for x in n.args]
        elif isinstance(n, RecordLit):
            n.fields = [(f, self.value(x)) for f, x in n.fields
                        if (".", n.ty, f) in self.live]
        elif isinstance(n, FieldGet):
            n.obj = self.value(n.obj)
        elif isinstance(n, Index):
            n.obj, n.key = self.value(n.obj), self.value(n.key)
        elif isinstance(n, Bin):
            n.l, n.r = self.value(n.l), self.value(n.r)
        elif isinstance(n, Un):
            n.e = self.value(n.e)
        elif isinstance(n, Range):
            n.lo, n.hi = self.value(n.lo), self.value(n.hi)
        elif isinstance(n, Block):
            n.stmts = [y for x in n.stmts[:-1] for y in self.done(x)] \
                + [self.value(x) for x in n.stmts[-1:]]
        elif isinstance(n, If):
            n.cond, n.then = self.value(n.cond), self.value(n.then)
            n.els = self.value(n.els) if n.els is not None else None
        elif isinstance(n, Match):
            n.scrut = self.value(n.scrut)
            n.arms = [(v, b, self.value(x)) for v, b, x in n.arms]
        elif isinstance(n, (Let, Assign, While, Return)):
            got = self.done(n)
            return got[0] if len(got) == 1 else Block(
                got + [Lit(True, n.line)], n.line)
        return n

    def only(self, n, bare=False):
        """`n` for what it does, as the body or an arm of something. `bare` is
           with no value after it, as a loop's body may be if it does any
           thing, and the arms of an `if` if none has one."""
        line = getattr(n, "line", 0)
        got = [y for x in n.stmts for y in self.done(x)] \
            if isinstance(n, Block) else self.done(n)
        return Block(got if bare and got else got + [Lit(True, line)], line)

    @staticmethod
    def bare(n):
        """Does this arm end with something done, and so with no value?"""
        return n is None or isinstance(n, Block) and bool(n.stmts) \
            and isinstance(n.stmts[-1], (Assign, While))

    def done(self, n):
        """`n` for what it does and not for its value: [statements]."""
        if n is None or isinstance(n, (Lit, Name)):
            return []
        if isinstance(n, Block):
            # A block's names are its own.
            got = [y for x in n.stmts for y in self.done(x)]
            if any(isinstance(x, Let) for x in got):
                return [Block(got + [Lit(True, n.line)], n.line)]
            return got
        if isinstance(n, Let):
            if (self.fn, n.name) in self.live:
                n.value = self.value(n.value)
                return [n]
            return self.done(n.value)
        if isinstance(n, Assign):
            if self.w.innermost(n.target, self.fn) in self.live:
                n.target, n.value = self.value(n.target), self.value(n.value)
                return [n]
            return self.done(n.value)
        if isinstance(n, Return):
            if ("result", self.fn) in self.live:
                n.e = self.value(n.e)
                return [n]
            return self.done(n.e) + [Return(Lit(True, n.line), n.line)]
        if isinstance(n, While):
            # It was proved to end. This only says that it was.
            n.cond, n.invariants = self.value(n.cond), []
            n.decreases = Lit(0, n.line)
            n.body = self.only(n.body, self.bare(n.body))
            return [n]
        if isinstance(n, If):
            bare = self.bare(n.then) and self.bare(n.els)
            a, b = self.only(n.then, bare), self.only(n.els, bare)
            none = [len(x.stmts) == 1 and isinstance(x.stmts[0], Lit)
                    for x in (a, b)]
            if all(none) and not self.w.acts(n.cond):
                return []
            if bare and none[1] and not none[0]:
                b = None
            elif bare and any(none):
                a, b = (x if e else Block(x.stmts + [Lit(True, n.line)], n.line)
                        for x, e in zip((a, b), none))
            n.cond, n.then, n.els = self.value(n.cond), a, b
            return [n]
        if isinstance(n, Match):
            n.scrut = self.value(n.scrut)
            n.arms = [(v, b, self.only(x)) for v, b, x in n.arms]
            return [n]
        if isinstance(n, Call) and not self.stays(n):
            return [y for x in n.args for y in self.done(x)]
        return [self.value(n)] if self.w.acts(n) else []

    def program(self, decls):
        out = []
        for d in decls:
            if isinstance(d, UseDecl):
                out.append(d)
            elif isinstance(d, TypeDecl):
                if d.kind == "record":
                    d.fields = [f for f in d.fields
                                if (".", d.name, f.name) in self.live]
                    # How long a list is, is of use to what compiles it.
                    d.where = [Bin("==", Call(Name("len"), [Name(f)]), Lit(n))
                               for w in d.where for f, n in exactly(w)
                               if any(x.name == f for x in d.fields)]
                    if not d.fields:
                        continue
                out.append(d)
            elif isinstance(d, FnDecl):
                if d.name == self.w.entry or d.body is None:
                    if d.name in self.w.reached:
                        self.fn = d.name
                        if d.body is not None:
                            d.body, d.ensures = self.value(d.body), []
                        out.append(d)
                elif ("runs", d.name) in self.live:
                    self.fn = d.name
                    d.requires, d.ensures, d.lemmas = [], [], []
                    if d.decreases is not None:
                        d.decreases = Lit(0, d.line)
                    if ("result", d.name) in self.live:
                        d.body = self.value(d.body)
                    else:
                        d.body, d.ret = self.only(d.body), \
                            TypeRef(BOOL, [], d.line)
                    d.params = [p for p, k in zip(d.params,
                                                  self.keeps[d.name]) if k]
                    out.append(d)
            else:
                out.append(d)
        return out


def prune(decls, checker, path, entry, why=None):
    """The program without what `entry` never uses, and its checker. `why`, a
       list, is told what stopped it if anything did."""
    from hewrun import Checker
    try:
        # The types are known by which node it is, so the copy is checked.
        mine = copy.deepcopy(decls)
        c = Checker(mine, path)
        c.check()
        w = Wanted(mine, c, entry)
        out = Pruned(w).program(mine)
        after = Checker(out, path)
        after.check()
        if after.errors:
            raise Whole("; ".join(after.errors[:3]))
        return out, after
    except Whole as e:
        if why is not None:
            why.append(str(e))
        return decls, checker
