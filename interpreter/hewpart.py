"""hew — a part of a value, without a copy of the whole.

    decls, checker = parts(decls, checker, path)

A function cannot give back a borrow, so one that looks something up gives a
copy of it, with every list it holds:

    fn cell_at(t: &Table, i: u32) -> Cell { if i < len(t.cells) { t.cells[i] } else { none() } }

and `cell_at(t, i).n` copies a whole cell to read a number. Here such a call
becomes one of `cell_at$of$n`, which gives `t.cells[i].n`. Likewise in

    let c = cell_at(t, i);

if only fields of `c` are ever read, each that is becomes a `let` of its own,
in the same place, so it is what it was whatever is written afterwards.

It runs after the proof, on what was proved, and changes nothing that the proof
or the interpreter is shown. Only a function that does nothing but look is
touched: it has no effect, writes nothing it is lent, and binds and loops over
nothing. So it does not matter how often it is asked, nor what is not asked for.
"""
import dataclasses

from hewast import (Bin, Block, Call, FieldGet, FnDecl, If, Index, Let, Lit,
                    Match, Name, RecordLit, Un)
from hewtype import App, Named, Ref

OF = "$of$"
PURE = (Bin, FieldGet, Index, Lit, Name, RecordLit, Un)


def walk(n):
    """All of it, clauses too: what is not seen there might be bound there."""
    if isinstance(n, (list, tuple)):
        for x in n:
            yield from walk(x)
    elif hasattr(n, "__dataclass_fields__"):
        yield n
        for f in n.__dataclass_fields__:
            yield from walk(getattr(n, f))


def plain(n):
    """Nothing but its value, and no call but for a length."""
    if isinstance(n, Call):
        return isinstance(n.fn, Name) and n.fn.id == "len" and plain(n.args)
    if isinstance(n, (list, tuple)):
        return all(map(plain, n))
    if hasattr(n, "__dataclass_fields__"):
        return isinstance(n, PURE) and all(
            plain(getattr(n, f)) for f in n.__dataclass_fields__)
    return True


def place(n):
    while isinstance(n, (FieldGet, Index)):
        n = n.obj
    return isinstance(n, Name)


def tails(n):
    """What it may give, or None if it does more than choose."""
    if isinstance(n, Block):
        return tails(n.stmts[0]) if len(n.stmts) == 1 else None
    if isinstance(n, If):
        if n.els is None or not plain(n.cond):
            return None
        a, b = tails(n.then), tails(n.els)
        return None if a is None or b is None else a + b
    if isinstance(n, Call) and isinstance(n.fn, Name) and plain(n.args) \
            or plain(n):
        return [n]
    return None


class Parts:
    def __init__(self, decls, checker):
        self.c, self.tc, self.types = checker, checker.tc, checker.types
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        self.asked, self.made, self.known = [], {}, {}
        self.bound, self.reads = {}, {}

    def heavy(self, t, seen=()):
        """Does it hold storage? And it, and all in it, may be left."""
        while isinstance(t, Ref):
            t = t.inner
        if isinstance(t, App):
            return t.name in ("list", "map", "ordered") and \
                all(self.leaves(a, seen) for a in t.args)
        if not isinstance(t, Named) or t.name not in self.types:
            return False
        d = self.types[t.name]
        return d.kind == "record" and any(
            self.heavy(self.tc.field_ty[t.name, f.name], seen + (t.name,))
            for f in d.fields if t.name not in seen)

    def leaves(self, t, seen=()):
        """Is there nothing linear in it?"""
        if isinstance(t, App):
            return t.name in ("list", "map", "ordered", "option") and \
                all(self.leaves(a, seen) for a in t.args)
        if not isinstance(t, Named):
            return not isinstance(t, Ref)
        d = self.types.get(t.name)
        if d is None or d.linear:
            return False
        if t.name in seen:
            return True
        seen += (t.name,)
        inner = [self.tc.field_ty[t.name, f.name] for f in d.fields] + [
            p for v, _ in d.variants for p in self.tc.variant_payload[v]]
        if d.kind == "alias":
            return False
        return all(self.leaves(p, seen) for p in inner)

    def looks(self, f):
        """Is `f` a function that only looks something up, and copies it?"""
        if f not in self.known:
            self.known[f] = self._looks(self.fns.get(f))
        return self.known[f]

    def _looks(self, d):
        if d is None or d.body is None or d.kind != "fn" or d.uses or \
                d.fails or d.budget is not None or d.decreases is not None:
            return False
        params, ret = self.tc.fn_sig[d.name]
        if any(isinstance(p, Ref) and p.mut or
               not isinstance(p, Ref) and self.heavy(p) for p in params):
            return False
        if not isinstance(ret, Named) or not self.heavy(ret) or \
                not self.leaves(ret):
            return False
        ends = tails(d.body)
        return ends is not None and any(
            place(e) and not isinstance(e, Name) for e in ends)

    def look(self, n):
        return isinstance(n, Call) and isinstance(n.fn, Name) and \
            plain(n.args) and self.looks(n.fn.id)

    def part(self, call, name):
        """The call that gives only the field `name` of what `call` does."""
        f = call.fn.id
        new = f + OF + name
        if new not in self.made:
            self.made[new] = None
            self.asked.append((f, name, new))
        return Call(Name(new, call.line), call.args, call.line)

    def only(self, n, name):
        """The body of a function that looks, for one field."""
        if isinstance(n, Block):
            return Block([self.only(n.stmts[0], name)], n.line)
        if isinstance(n, If):
            return If(n.cond, self.only(n.then, name), self.only(n.els, name),
                      n.line)
        if isinstance(n, RecordLit):
            return dict(n.fields)[name]
        return self.part(n, name) if self.look(n) else \
            FieldGet(n, name, n.line)

    def split(self, s, fn):
        """The fields read of what `s` binds, if that is all that is done."""
        if not isinstance(s, Let) or s.handler is not None or \
                s.ty is not None or not self.look(s.value):
            return None
        if self.bound.setdefault(fn.name, self.binds(fn)).get(s.name) != 1:
            return None
        uses = self.reads[fn.name]
        return sorted(uses.get(s.name, ())) if s.name in uses else None

    def binds(self, fn):
        """How often each name is bound; and of those only read by the field,
           which fields. A name that is all of a target is not such a one."""
        many, whole, fields = {}, {}, {}
        for p in fn.params:
            many[p.name] = many.get(p.name, 0) + 1
        for n in walk(fn.body):
            names = []
            if isinstance(n, Let):
                names = [n.name]
            elif isinstance(n, Match):
                names = [x for a in n.arms for x in (
                    [a[1]] if isinstance(a[1], str) else a[1] or [])]
            elif type(n).__name__ == "Quant":
                names = [n.var]
            elif isinstance(n, FieldGet) and isinstance(n.obj, Name):
                fields.setdefault(n.obj.id, []).append(n.name)
            elif isinstance(n, Name):
                whole[n.id] = whole.get(n.id, 0) + 1
            elif type(n).__name__ == "Assign":
                t = n.target
                while isinstance(t, (FieldGet, Index)):
                    t = t.obj
                if isinstance(t, Name):     # written: it is a value of its own
                    whole[t.id] = whole.get(t.id, 0) + 1
            elif type(n).__name__ in ("Task", "Hold", "Serve", "Within"):
                for x in walk(n):
                    if isinstance(x, Name):
                        whole[x.id] = whole.get(x.id, 0) + 1
            for x in names:
                many[x] = many.get(x, 0) + 1
        self.reads[fn.name] = {x: set(fs) for x, fs in fields.items()
                               if whole.get(x, 0) == len(fs)}
        return many

    def lent(self, fn):
        """Names of which a part is lent to be written."""
        out = set()
        for n in walk(fn.body):
            if isinstance(n, Call) and isinstance(n.fn, Name):
                sig = self.tc.fn_sig.get(n.fn.id)
                for i, a in enumerate(n.args):
                    if sig and i < len(sig[0]) and not (
                            isinstance(sig[0][i], Ref) and sig[0][i].mut):
                        continue
                    if sig is None and n.fn.id == "len":
                        continue
                    while isinstance(a, (FieldGet, Index)):
                        a = a.obj
                    if isinstance(a, Name):
                        out.add(a.id)
        return out

    def value(self, n, fn):
        """`n` with every such call and `let` put right. The same node, if
           there is none in it."""
        if isinstance(n, (list, tuple)):
            got = []
            for x in n:
                fs = self.split(x, fn) if isinstance(n, list) else None
                if fs is not None and x.name not in self.lends:
                    self.gone.add(x.name)
                    got += [Let(x.name + OF + f, self.part(x.value, f), None,
                                x.line) for f in fs]
                else:
                    got.append(self.value(x, fn))
            same = len(got) == len(n) and all(a is b for a, b in zip(got, n))
            return n if same else type(n)(got)
        if not hasattr(n, "__dataclass_fields__"):
            return n
        if isinstance(n, FieldGet):
            if isinstance(n.obj, Name) and n.obj.id in self.gone:
                return Name(n.obj.id + OF + n.name, n.line)
            if self.look(n.obj):
                return self.part(n.obj, n.name)
        new = {f: self.value(getattr(n, f), fn) for f in n.__dataclass_fields__}
        return n if all(new[f] is getattr(n, f) for f in new) else \
            dataclasses.replace(n, **new)

    def function(self, d):
        self.bound, self.reads, self.gone = {}, {}, set()
        self.lends = self.lent(d)
        body = self.value(d.body, d)
        return d if body is d.body else dataclasses.replace(d, body=body)

    def program(self, decls):
        out = [self.function(d) if isinstance(d, FnDecl) and d.body is not None
               and d.kind == "fn" else d for d in decls]
        while self.asked:
            f, name, new = self.asked.pop()
            d = self.fns[f]
            [ty] = [x.ty for x in self.types[self.tc.fn_sig[f][1].name].fields
                    if x.name == name]
            out.append(dataclasses.replace(
                d, name=new, ret=ty, requires=[], ensures=[], lemmas=[],
                body=self.only(d.body, name)))
        return out


def parts(decls, checker, path):
    """The program that copies only what it reads, and its checker."""
    from hewrun import Checker
    p = Parts(decls, checker)
    out = p.program(decls)
    if not p.made:
        return decls, checker
    c = Checker(out, path)
    c.check()
    return (decls, checker) if c.errors else (out, c)
