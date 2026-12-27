"""hew — the code a `map` and an `ordered` run on.

It is hew, in `core/`, and proved there, by the suite. For each type of map in
a program the compiler takes a copy, under names no program can write, with the
map's own type of value for `Val`: the code moves values and never looks in
one. So what is trusted here is that a proof for one type of value or key holds
for another, and what `hewc.py` does with the answers.

Keys that are integers are `u64` in there, or `u32` where that is enough, which
is half the memory or less. A signed one has its top bit turned over on the way
in and back on the way out, which keeps their order. A key can be a record of
integers instead, and then that is its `Id`.
"""
from __future__ import annotations
import os

from hewast import (Assign, Block, FieldGet, FnDecl, Name, RecordLit, TypeDecl,
                    TypeRef, While)
from hewmod import read_module, rename
from hewrun import walk
from hewtype import INTS, MAPS, App, Prim, Ref, key_fields, underlying

CORE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                    "core")
FILE = {"map": "hashed.hew", "ordered": "ordered.hew"}


def id_of(key, types):
    """What a key is in there."""
    if key_fields(key, types):
        return key
    return Prim("u64" if INTS[key.name] > 32 else "u32")


def ref_of(t):
    """A type, as it would be written."""
    return TypeRef(t.name, [ref_of(a) for a in getattr(t, "args", ())])


def maps_in(checker):
    """Every type of map the program has, through whatever names it, and those
       in the values of others."""
    tc, types = checker.tc, checker.types
    out, seen = {}, set()
    todo = [*tc.found.values(), *tc.field_ty.values(),
            *(t for ts in tc.variant_payload.values() for t in ts),
            *(t for ps, ret in tc.fn_sig.values() for t in (*ps, ret))]
    while todo:
        t = todo.pop()
        t = t.inner if isinstance(t, Ref) else t
        if t is None or t in seen:
            continue
        seen.add(t)
        t = underlying(t, types)
        if isinstance(t, App):
            todo += t.args
            if t.name in MAPS:
                out[plain(t, types)] = None
    return list(out)


def plain(t, types):
    """A type with every alias in it looked through."""
    t = underlying(t.inner if isinstance(t, Ref) else t, types)
    return App(t.name, tuple(plain(a, types) for a in t.args)) \
        if isinstance(t, App) else t


# What is in an entry for the proof alone.
EVIDENCE = {"hashed.hew": ("Entry", "row")}


def without(decls, record, field):
    """`decls`, proved, less a field that only clauses read and so less every
       clause. If any code does read it, that is a fault in core/."""
    out = []
    for d in decls:
        if isinstance(d, TypeDecl) and d.name == record:
            d.fields = [f for f in d.fields if f.name != field]
        if isinstance(d, FnDecl):
            if d.is_fact and any(isinstance(n, FieldGet) and n.name == field
                                 for n in walk(d.body)):
                continue
            d.requires, d.ensures = [], []
            for n in walk(d.body):
                if isinstance(n, While):
                    n.invariants = []
                elif isinstance(n, RecordLit) and n.ty == record:
                    n.fields = [f for f in n.fields if f[0] != field]
                elif isinstance(n, Block):
                    n.stmts = [s for s in n.stmts if not (
                        isinstance(s, Assign) and isinstance(s.target, FieldGet)
                        and s.target.name == field
                        and isinstance(s.value, Name))]
            assert not any(isinstance(n, FieldGet) and n.name == field
                           for n in walk(d.body)), f"{d.name} reads {field}"
        out.append(d)
    return out


def with_cores(decls, checker, path):
    """The program, with the code its maps run on. Also the ending that the
       names of each map's code have."""
    from hewrun import Checker
    ends, more = {}, []
    for t in maps_in(checker):
        end = ends[t] = f"@{len(ends)}"
        mine = read_module(os.path.join(CORE, FILE[t.name]))
        if FILE[t.name] in EVIDENCE:
            mine = without(mine, *EVIDENCE[FILE[t.name]])
        for d in mine:
            if isinstance(d, TypeDecl):
                own = {"Val": t.args[1], "Id": id_of(t.args[0], checker.types)}
                if d.name in own:
                    d = TypeDecl(d.name, "alias", [], [], ref_of(own[d.name]),
                                 [], d.line)
            more.append((end, d))
    if not ends:
        return decls, checker, ends
    names = {}
    for end, d in more:
        names.setdefault(end, {})[d.name] = d.name + end
    out = list(decls)
    for end, d in more:
        if isinstance(d, TypeDecl) and d.base is not None \
                and d.name in ("Val", "Id"):
            # What it stands for is the program's name and not one of these.
            d.name += end
            out.append(d)
        else:
            out.append(rename(d, names[end]))
    c = Checker(out, path)
    c.check()
    if c.errors:
        raise AssertionError("core/ does not check: " + "\n".join(c.errors))
    return out, c, ends
