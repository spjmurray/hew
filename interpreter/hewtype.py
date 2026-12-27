"""hew — the type language.

Until now parameter and field types were parsed and ignored: six places in
the checker touched `p.ty.name`, all of them string-munging to spot `&mut`
or look up a linear type. Everything hew checked — effect containment,
error rows, specification purity, termination, linearity — was checked
syntactically over NAMES.

That was the prerequisite blocking three separate things: the static half
of a formal specification (you cannot write typing rules for a language
with no types), verification condition generation (a solver needs sorts),
and two compromises the adversarial reviews forced — a field write edged
to *every* refined type because the target's type was unknowable, and
`xs[i]` could not be told from a map lookup.

FAIL CLOSED, per principle 7. There is no `any`, no gradual typing and no
inferred hole: an expression whose type cannot be determined is an error.
A bare `list` is a hole, so the element type is written.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Any, Optional
import os

STD = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "std")


# ── the types ───────────────────────────────────────────────────────────

@dataclass(frozen=True)
class Prim:
    name: str                       # bool | string | u8..u64 | i8..i64

    def __str__(self):
        return self.name


@dataclass(frozen=True)
class Named:
    name: str                       # a declared record, sum, alias or linear

    def __str__(self):
        return self.name


@dataclass(frozen=True)
class App:
    name: str                       # list | set | tuple
    args: tuple

    def __str__(self):
        return f"{self.name}<{', '.join(str(a) for a in self.args)}>"


@dataclass(frozen=True)
class Ref:
    inner: Any
    mut: bool

    def __str__(self):
        return ("&mut " if self.mut else "&") + str(self.inner)


@dataclass(frozen=True)
class Var:
    """A type variable. Builtin signatures only — hew has no user
       generics yet, and inventing them here would be inventing a feature
       rather than specifying one."""
    name: str

    def __str__(self):
        return f"'{self.name}"


# An integer literal has no width of its own; it takes the width of what
# it is used as. Without this every comparison against a constant would
# need a cast, and the corpus would be nothing but casts.
INT_LIT = Prim("intlit")

SIGNED = {"i8": 8, "i16": 16, "i32": 32, "i64": 64}
UNSIGNED = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}
INTS = {**SIGNED, **UNSIGNED}
FLOATS = {"f32": 32, "f64": 64}
PRIMS = set(INTS) | set(FLOATS) | {"bool", "string"}
CONTAINERS = {"list": 1, "set": 1, "tuple": None, "map": 2, "ordered": 2,
              "held": 1}
# Values by key. An `ordered` can also be asked about the order of its keys.
MAPS = ("map", "ordered")
MOST_KEYS = 4294967294              # that one ever has

BOOL = Prim("bool")
STR = Prim("string")
U32 = Prim("u32")


def is_int(t) -> bool:
    return isinstance(t, Prim) and (t.name in INTS or t is INT_LIT)


def is_float(t) -> bool:
    return isinstance(t, Prim) and t.name in FLOATS


def holds_float(t, types, seen=()):
    """Is there a float in one of these? Then two of them are not compared
       for equality: a NaN is not equal to itself."""
    t = underlying(strip(t), types) if t is not None else None
    if isinstance(t, App):
        return any(holds_float(a, types, seen) for a in t.args)
    d = types.get(t.name) if isinstance(t, Named) else None
    if d is None or t in seen:
        return is_float(t)
    refs = [f.ty for f in d.fields] + [p.ty for _, ps in d.variants for p in ps]
    return any(holds_float(of_ref(x), types, (*seen, t)) for x in refs)


def strip(t):
    """A borrow reads as the thing borrowed."""
    return t.inner if isinstance(t, Ref) else t


class TypeError_(Exception):
    pass


# ── from the parser's TypeRef to a type ─────────────────────────────────

def resolve(ref, decls, where, errs):
    """A TypeRef names a type or it does not. There is no third option."""
    if ref is None:
        return None
    name = ref.name
    mut = False
    if name.startswith("&mut "):
        name, mut = name[5:], True
    elif name.startswith("&"):
        name = name[1:]
    inner = _resolve_base(name, ref, decls, where, errs)
    if inner is None:
        return None
    if ref.name.startswith("&"):
        return Ref(inner, mut)
    return inner


def _resolve_base(name, ref, decls, where, errs):
    if name in PRIMS:
        if ref.args:
            errs.append((ref.line, f"{where}: {name} takes no type arguments"))
        return Prim(name)
    if name in CONTAINERS:
        want = CONTAINERS[name]
        args = tuple(resolve(a, decls, where, errs) for a in ref.args)
        if any(a is None for a in args):
            return None
        if want is None:                       # tuple: two or more
            if len(args) < 2:
                errs.append((ref.line, f"{where}: tuple needs at least two "
                                       f"element types, as tuple<A, B>"))
                return None
        elif len(args) != want and name in MAPS:
            errs.append((ref.line, f"{where}: {name} needs the types of its "
                                   f"keys and values written, as "
                                   f"{name}<K, V>"))
            return None
        elif len(args) != want:
            errs.append((ref.line,
                         f"{where}: {name} needs its element type written, "
                         f"as {name}<T>. A bare `{name}` is a hole, and a "
                         f"hole is what a type checker exists to refuse"))
            return None
        if name in MAPS:
            if not is_int(underlying(args[0], decls)) \
                    and not key_fields(args[0], decls):
                errs.append((ref.line, f"{where}: the keys of "
                                       f"{'a map' if name == 'map' else 'an ordered'}"
                                       f" are integers, or records of nothing "
                                       f"but integers, not {args[0]}"))
                return None
            if holds_linear(args[1], decls):
                errs.append((ref.line, f"{where}: a {name} cannot hold a "
                                       f"{args[1]}, which is linear: `forget` "
                                       f"would lose one"))
                return None
        return App(name, args)
    if name in decls:
        if ref.args:
            errs.append((ref.line, f"{where}: {name} takes no type arguments"))
        return Named(name)
    errs.append((ref.line, f"{where}: no such type {name!r}"))
    return None


def key_fields(t, decls):
    """The fields of a record that can be a key, each with its type: a plain
       one, of nothing but integers. Otherwise none. Of two such the lesser is
       the one with less in the first field, as declared, where they differ."""
    t = underlying(t, decls)
    d = decls.get(t.name) if isinstance(t, Named) else None
    if d is None or d.kind != "record" or d.linear:
        return []
    out = [(f.name, underlying(of_ref(f.ty), decls)) for f in d.fields]
    return out if all(is_int(ty) for _, ty in out) else []


def holds_linear(t, decls, seen=()):
    """Is there a linear value in one of these?"""
    if isinstance(t, App):
        return any(holds_linear(a, decls, seen) for a in t.args)
    d = decls.get(t.name) if isinstance(t, Named) else None
    if d is None or t in seen:
        return False
    refs = [f.ty for f in d.fields] + [p.ty for _, ps in d.variants for p in ps]
    if d.kind == "alias" and d.base is not None:
        refs.append(d.base)
    return d.linear or any(holds_linear(of_ref(x), decls, (*seen, t))
                           for x in refs)


# ── assignability ───────────────────────────────────────────────────────

def assignable(src, dst, types) -> bool:
    """Can a `src` be used where a `dst` is wanted?"""
    if src is None or dst is None:
        return True                 # an earlier error; do not pile on
    if src == dst:
        return True

    # an integer literal takes the width it is used at
    if src is INT_LIT and is_int(dst):
        return True
    if dst is INT_LIT and is_int(src):
        return True

    # widening is implicit, narrowing is not: u8 -> u32 yes, u32 -> u8 no.
    if isinstance(src, Prim) and isinstance(dst, Prim) \
            and src.name in INTS and dst.name in INTS:
        same_sign = (src.name in SIGNED) == (dst.name in SIGNED)
        return same_sign and INTS[dst.name] >= INTS[src.name]

    # reading through a borrow. Not for a linear type: moving out of a
    # borrow is the one thing a borrow exists to prevent.
    if isinstance(src, Ref) and not isinstance(dst, Ref):
        inner = src.inner
        if isinstance(inner, Named):
            t = types.get(inner.name)
            if t is not None and t.linear:
                return False
        return assignable(inner, dst, types)

    # &mut T satisfies &T, not the reverse
    if isinstance(src, Ref) and isinstance(dst, Ref):
        return src.inner == dst.inner and (src.mut or not dst.mut)

    # What a standing task keeps, lent for one call. Whoever has it has only
    # the right to ask, so there is nothing else to do with one.
    if holds(src) and isinstance(dst, Ref):
        return src.args[0] == dst.inner

    # lending something you own. hew has no `&x` operator, so the borrow
    # is implicit at the call site — which is what the runtime already
    # does: a borrowed parameter never enters the frame's owned set.
    if not isinstance(src, Ref) and isinstance(dst, Ref):
        return assignable(src, dst.inner, types)

    # A refinement is one-way. Forgetting it is implicit — a Prefix IS a
    # u8 and reads as one. Acquiring it is not: that is a claim about the
    # value, and the only place a claim like that is checked is an
    # explicit construction, `Prefix(x)`. This asymmetry is the whole
    # fix; while a refinement resolved in both directions, any u8 passed
    # as a Prefix and nothing ever demanded the check.
    if refined(dst, types) is not None and refined(src, types) is None:
        return False
    if refined(src, types) is not None:
        return assignable(underlying(src, types), dst, types)

    # a plain alias stands for its base, in either direction
    s2, d2 = unalias(src, types), unalias(dst, types)
    if (s2, d2) != (src, dst):
        return assignable(s2, d2, types)
    return False


# What stands for something the host has, and who makes it. A number that a
# program made up would be somebody else's.
SEALED = {"net.Socket": "`serve`", "net.Connection": "`dial`",
          "file.File": "`add_to`"}


def of_std(name, line):
    """`net.dial` for what `std/net.hew` calls that, else None."""
    f = getattr(line, "file", None)
    if f and os.path.dirname(os.path.abspath(f)) == STD:
        return os.path.splitext(os.path.basename(f))[0] + "." \
            + name.split("$")[-1]


def socket(types):
    """What the program calls the `Socket` of `std/net.hew`, by the file that
       it came from, as anyone may call a type that."""
    for name, d in types.items():
        if of_std(name, d.line) == "net.Socket":
            return name


def holds(t):
    return isinstance(t, App) and t.name == "held"


def unalias(t, types, depth=0):
    """A type's IDENTITY. `type Port = u32` means a Port IS a u32 and
       resolves; `type Prefix = u8 where this <= 32` does NOT.

    A refinement is not a transparent alias. It carries an obligation at
    construction and a hypothesis at use, and resolving it away loses
    both: `assignable(u8, Prefix)` came out true, so nothing ever
    demanded the check, and the `where` was never assumed in a body
    either. Use `underlying` where the representation is what is
    wanted — a width, a sort, an arithmetic result.

    Bounded, because a cyclic alias is a declaration error rather than a
    reason to hang."""
    while isinstance(t, Named) and depth < 16:
        d = types.get(t.name)
        if d is None or d.kind != "alias" or d.base is None or d.where:
            return t
        t = _alias_base(d)
        depth += 1
    return t


def _alias_base(d):
    """What an alias stands for, type arguments included.

    `type Trail = list<Step>` used to resolve to a bare `list`: the
    arguments were dropped, so every quantifier over a Trail was refused
    with "quantifies over a list or set, not list" — the args were gone
    and the message could not say so."""
    return of_ref(d.base)


def of_ref(ref):
    """A TypeRef already known to resolve, as a type."""
    if ref.args:
        return App(ref.name, tuple(map(of_ref, ref.args)))
    return Prim(ref.name) if ref.name in PRIMS else Named(ref.name)


def underlying(t, types, depth=0):
    """A type's REPRESENTATION: through refinements as well as aliases.

    What a width, a solver sort or an arithmetic result is computed
    from. `underlying(Prefix) == u8`; `unalias(Prefix) == Prefix`."""
    while isinstance(t, Named) and depth < 16:
        d = types.get(t.name)
        if d is None or d.kind != "alias" or d.base is None:
            return t
        t = _alias_base(d)
        depth += 1
    return t


def refined(t, types):
    """The declaration whose `where` a value of this type must satisfy,
       or None. Only a refined scalar: a record checks at its literal."""
    if not isinstance(t, Named):
        return None
    d = types.get(t.name)
    if d is None or d.kind != "alias" or not d.where:
        return None
    return d


def common(a, b, types):
    """What a choice between an `a` and a `b` is: a type that both are, or
       None if there is not one. A refinement only one of them carries is
       dropped, because nobody checked it of the other."""
    if a is None or b is None:
        return b if a is None else a
    for x, y in ((a, b), (b, a)):
        if x is INT_LIT and refined(y, types) is not None:
            return underlying(y, types)
    if a is INT_LIT:
        return b if assignable(a, b, types) else None
    if assignable(b, a, types):
        return a
    return b if assignable(a, b, types) else None


def unify_num(a, b):
    """The type of an arithmetic result: the wider of the two, with a
       literal taking the other's width."""
    if a is INT_LIT:
        return b
    if b is INT_LIT:
        return a
    if isinstance(a, Prim) and isinstance(b, Prim) \
            and a.name in INTS and b.name in INTS:
        return a if INTS[a.name] >= INTS[b.name] else b
    return a


# ── builtin signatures ──────────────────────────────────────────────────
#
# Written down rather than asserted in a comment. The arity that is total
# is in SPEC_BUILTINS; this is the shape.

T, U, V = Var("t"), Var("u"), Var("v")

# Some integer type, the same wherever it appears. An integer literal's
# type used to stand in for this, so `abs(n)` on an i32 came back with no
# type at all and was then taken for a u32.
N = Var("int")

BUILTIN_SIGS = {
    "len":      ([Var("c")], U32),
    "empty":    ([Var("c")], BOOL),
    "abs":      ([N], N),
    "popcount": ([N], U32),
    "scatter":  ([Prim("u64"), Prim("u64"), U32], U32),
    "min":      ([N, N], N),
    "max":      ([N, N], N),
    "shl":      ([U32, N], U32),
    "shr":      ([U32, N], U32),
    "append":   ([App("list", (T,)), T], App("list", (T,))),
    # Not in SPEC_BUILTINS: its answer is not a function of what it is given.
    "make_room": ([App("list", (T,)), U32], BOOL),
    # `old(e)` is e's value on entry, so it has e's type.
    "old":      ([T], T),
    "pair":     ([T, U], App("tuple", (T, U))),
    "triple":   ([T, U, V], App("tuple", (T, U, V))),
    "set":      (None, None),        # variadic; handled at the call site
    "f32_from_bits": ([U32], Prim("f32")),
    "f64_from_bits": ([Prim("u64")], Prim("f64")),
}

# Those of a float, of either width. None has a line in SPEC_BUILTINS, so that
# no specification can ask. A type's name is the conversion to it.
FLOAT_OPS = ("sqrt", "to_bits", *FLOATS, *INTS)


# What is done with a map: what it takes and what it gives, in the terms of the
# map it is given.
FLOAT_COMPARE = ("==", "!=", "<", ">", "<=", ">=")
FLOAT_ARITH = ("+", "-", "*", "/")

MAP_OPS = {
    "has":    ("mk", "bool"),
    "keep":   ("mkv", "m"),
    "forget": ("mk", "m"),
    "keys":   ("m", "ks"),
    "lowest": ("m", "k"),
    "highest": ("m", "k"),
    "key_above": ("mk", "k"),
    "key_below": ("mk", "k"),
}
ORDER_OPS = ("lowest", "highest", "key_above", "key_below")


def instantiate(sig, args, types):
    """Match a builtin's scheme against actual argument types. Tiny: one
       pass, no occurs check, because there are no nested schemes."""
    params, ret = sig
    binding = {}

    def bind(p, a):
        if p is N:
            a = underlying(strip(a), types) if a is not None else None
            if a is None or not is_int(a):
                return a is None
            was = binding.get(p.name, a)
            binding[p.name] = unify_num(was, a)
            return assignable(was, binding[p.name], types) \
                and assignable(a, binding[p.name], types)
        if isinstance(p, Var):
            if p.name in binding:
                return assignable(a, binding[p.name], types) or \
                    assignable(binding[p.name], a, types)
            binding[p.name] = strip(a)
            return True
        if isinstance(p, App):
            # Match against the REPRESENTATION. A refined `Trail` is a
            # `list<Step>` for the purpose of being read, so `append`
            # takes one; what it may not do is hand one back, which
            # assignability enforces separately.
            sa = underlying(strip(a), types)
            if not isinstance(sa, App):
                return False
            if p.name != sa.name or len(p.args) != len(sa.args):
                return False
            return all(bind(x, y) for x, y in zip(p.args, sa.args))
        return assignable(a, p, types)

    if len(params) != len(args):
        return None, None
    ok = all(bind(p, a) for p, a in zip(params, args))
    return (subst(ret, binding) if ok else None), binding


def subst(t, binding):
    if isinstance(t, Var):
        return binding.get(t.name, t)
    if isinstance(t, App):
        return App(t.name, tuple(subst(a, binding) for a in t.args))
    if isinstance(t, Ref):
        return Ref(subst(t.inner, binding), t.mut)
    return t


# ── inference and checking ──────────────────────────────────────────────

class TypeChecker:
    """One pass over every region the Checker already enumerates.

    The region machinery was built for the specification rules and turns
    out to be exactly what a type checker wants: each region carries its
    own scope, so there is one place that knows what is visible where,
    and the type checker does not get to invent a second answer."""

    def __init__(self, c):
        self.found = {}                  # id of an expression -> its type
        self.c = c                      # the Checker: types, fns, effects
        self.errs: list[tuple] = []
        # The type a value is expected to have, when one is known — a
        # declared `let`. Only an empty collection literal needs it.
        self.expected = None
        self.in_clause = False          # of a loop, inside a body
        self.made = None                # see `hosts`
        self.fn_sig = {}                # name -> ([param types], ret)
        self.field_ty = {}              # (type, field) -> type
        self.held = None                # see `given_back`
        self.variant_payload = {}       # variant -> [types]
        self.assign_target = {}         # id(Assign) -> type name written to
        self.build_decl_types()

    def err(self, line, msg):
        self.errs.append((line, msg))

    # ── declarations first: a body cannot be typed before the signatures
    def build_decl_types(self):
        for t in self.c.types.values():
            for f in t.fields:
                ty = resolve(f.ty, self.c.types, f"field {t.name}.{f.name}",
                             self.errs)
                self.field_ty[(t.name, f.name)] = ty
            for vn, payload in t.variants:
                self.variant_payload[vn] = [
                    resolve(p.ty, self.c.types, f"variant {vn}", self.errs)
                    for p in payload]
            if t.kind == "alias" and t.base is not None:
                resolve(t.base, self.c.types, f"type {t.name}", self.errs)
        for fn in self.c.fns.values():
            ps = [resolve(p.ty, self.c.types,
                          f"{fn.kind} {fn.name}, parameter {p.name}", self.errs)
                  for p in fn.params]
            ret = resolve(fn.ret, self.c.types,
                          f"{fn.kind} {fn.name}, return type", self.errs) \
                if fn.ret is not None else None
            if fn.ret is None:
                self.err(fn.line, f"{fn.kind} {fn.name} declares no return "
                                  f"type. A signature is the whole contract; "
                                  f"it does not get to omit half of it")
            self.fn_sig[fn.name] = (ps, ret)
        for e in self.c.effects.values():
            for op in e.ops:
                self.fn_sig[f"{e.name}.{op.name}"] = (
                    [resolve(p.ty, self.c.types, f"{e.name}.{op.name}",
                             self.errs) for p in op.params],
                    resolve(op.ret, self.c.types, f"{e.name}.{op.name}",
                            self.errs) if op.ret is not None else None)

    # ── the regions
    def check(self):
        for r in self.c.regions():
            if r.kind in ("invariant", "loop_decreases"):
                continue          # typed inline, where their scope is real
            env = self.scope_types(r)
            if env is None:
                continue
            want = BOOL if r.kind in ("requires", "ensures", "when",
                                      "where", "op_requires", "invariant") \
                else None
            if r.kind in ("decreases", "loop_decreases"):
                want = INT_LIT
            got = self.infer(r.node, env, r)
            if want is not None and got is not None \
                    and not assignable(got, want, self.c.types):
                self.err(r.line, f"{r.where()} has type {got}, but a "
                                 f"`{r.kind.replace('loop_', '')}` must be "
                                 f"{want}")
            if r.kind in ("body", "fact"):
                ret = self.fn_sig.get(r.owner, (None, None))[1]
                if ret is not None and got is not None \
                        and not assignable(got, ret, self.c.types):
                    self.err(r.line, f"{r.owner} returns {ret} but its body "
                                     f"has type {got}")
        return self.errs

    def scope_types(self, r):
        """The region's scope, with types. The Checker's version is a set
           of names; this is the same set, resolved."""
        env = {}
        owner = r.owner
        if owner in self.c.fns:
            fn = self.c.fns[owner]
            ps, ret = self.fn_sig[owner]
            for p, t in zip(fn.params, ps):
                env[p.name] = t
            if r.kind == "ensures":
                env["result"] = ret
            if r.kind == "when":
                for fv in fn.fails:
                    if fv.when is r.node:
                        for f in fv.payload:
                            env[f.name] = resolve(
                                f.ty, self.c.types,
                                f"payload {fv.name}.{f.name}", self.errs)
        elif owner.startswith("type "):
            tn = owner[5:]
            t = self.c.types[tn]
            for f in t.fields:
                env[f.name] = self.field_ty.get((tn, f.name))
            env["this"] = Named(tn)
        elif "." in owner and owner in self.fn_sig:
            eff, op = owner.split(".", 1)
            opd = next((o for o in self.c.effects[eff].ops if o.name == op), None)
            if opd is None:
                return None
            for p, t in zip(opd.params, self.fn_sig[owner][0]):
                env[p.name] = t
        else:
            return None
        return env

    # ── expressions
    def infer(self, n, env, r):
        """The type, and a note of it: ownership asks later what each
           expression in a body was found to be."""
        t = self.infer_(n, env, r)
        if n is not None:
            self.found[id(n)] = t
        if (r.is_spec or self.in_clause) and t is not None \
                and is_float(underlying(strip(t), self.c.types)):
            self.err(getattr(n, "line", r.line) or r.line,
                     f"{r.where()}: a specification reads an {strip(t)}.\n"
                     f"        A proof knows nothing of a float, so nothing "
                     f"can be claimed of one. Work it out in a `fn` and claim "
                     f"something of the integer or the list that comes of it")
        return t

    def infer_(self, n, env, r):
        from hewast import (Lit, Name, Bin, Un, Call, FieldGet, Index,
                            RecordLit, Quant, Let, Try, Raise, Match, If,
                            Block, While, Assign, Return, Within, Task,
                            Hold, Serve)
        if n is None:
            return None
        ln = getattr(n, "line", r.line) or r.line

        if isinstance(n, Lit):
            if isinstance(n.value, bool):
                return BOOL
            if isinstance(n.value, int):
                return INT_LIT
            if isinstance(n.value, float):
                return Prim(f"f{n.value.width}")
            return STR

        if isinstance(n, Name):
            if n.id in env:
                return env[n.id]
            if n.id in self.variant_payload:
                if self.variant_payload[n.id]:
                    self.err(ln, f"{r.where()}: variant {n.id} carries a "
                                 f"payload and must be constructed with one")
                return Named(self.c.variant_owner[n.id])
            self.err(ln, f"{r.where()} names {n.id!r}, which is not in scope")
            return None

        if isinstance(n, Block):
            env = dict(env)
            last = None
            for s in n.stmts:
                last = self.infer_stmt(s, env, r)
            return last

        if isinstance(n, Un):
            t = self.infer(n.e, env, r)
            if n.op == "!":
                self.want(t, BOOL, ln, r, "`!` operand")
                return BOOL
            if t is not None and is_float(underlying(strip(t), self.c.types)):
                return underlying(strip(t), self.c.types)
            if t is not None and not is_int(strip(t)):
                self.err(ln, f"{r.where()}: unary `-` wants a number, "
                             f"not {t}")
            return t

        if isinstance(n, Bin):
            return self.infer_bin(n, env, r, ln)

        if isinstance(n, If):
            self.want(self.infer(n.cond, env, r), BOOL, ln, r, "`if` condition")
            a = self.infer(n.then, env, r)
            b = self.infer(n.els, env, r) if n.els is not None else None
            if n.els is None:
                return a
            t = common(a, b, self.c.types)
            if t is None and a is not None and b is not None:
                self.err(ln, f"{r.where()}: the branches of `if` have types "
                             f"{a} and {b}, which do not agree"
                             + (". An assignment is worth what it assigns: "
                                "end both with `true`"
                                if BOOL in (a, b) and (is_int(other := (
                                    b if a == BOOL else a))
                                    or is_float(other)) else ""))
            return t

        if isinstance(n, FieldGet):
            o = strip(self.infer(n.obj, env, r))
            if o is None:
                return None
            o = underlying(o, self.c.types)
            if isinstance(o, Named):
                key = (o.name, n.name)
                if key in self.field_ty:
                    return self.field_ty[key]
                if n.name in self.variant_payload.get("", []):
                    return None
                # a variant payload field, bound positionally
                self.err(ln, f"{r.where()}: {o.name} has no field "
                             f"{n.name!r}")
                return None
            self.err(ln, f"{r.where()}: {o} is not a record, so it has no "
                         f"field {n.name!r}")
            return None

        if isinstance(n, Index):
            o = underlying(strip(self.infer(n.obj, env, r)), self.c.types)
            k = self.infer(n.key, env, r)
            if o is None:
                return None
            if isinstance(o, App) and o.name == "list":
                self.want(k, U32, ln, r, "a list index")
                return o.args[0]
            if isinstance(o, App) and o.name in MAPS:
                self.want(k, o.args[0], ln, r, f"a key of a {o.name}")
                return o.args[1]
            if isinstance(o, App) and o.name == "tuple":
                self.err(ln, f"{r.where()}: a tuple is indexed by a literal "
                             f"position, not a value")
                return None
            self.err(ln, f"{r.where()}: {o} cannot be indexed with `[]`")
            return None

        if isinstance(n, RecordLit):
            return self.infer_record(n, env, r, ln)

        if isinstance(n, Quant):
            return self.infer_quant(n, env, r, ln)

        if isinstance(n, Call):
            return self.infer_call(n, env, r, ln)

        if isinstance(n, Try):
            return self.infer(n.inner, env, r)

        if isinstance(n, Raise):
            self.infer_raise(n, env, r, ln)
            return None                     # a raise has no value

        if isinstance(n, Match):
            return self.infer_match(n, env, r, ln)

        if isinstance(n, Return):
            return self.infer(n.e, env, r)

        if isinstance(n, Within):
            self.want(self.infer(n.ms, env, r), U32, ln, r, "a `within` budget")
            a = self.infer(n.body, env, r)
            b = self.infer(n.els, env, r)
            if a is not None and b is not None \
                    and not assignable(b, a, self.c.types):
                self.err(ln, f"{r.where()}: a `within` body has type {a} and "
                             f"its `else` has {b}; both are the value of the "
                             f"expression and must agree")
            return a

        if isinstance(n, Hold):
            a = self.infer(n.call, env, r)
            d = self.c.types.get(a.name) if isinstance(a, Named) else None
            if a is not None and (d is None or d.kind != "record"):
                self.err(ln, f"{r.where()}: a `hold` keeps a record, and is "
                             f"given a {a}")
                return None
            return App("held", (a,)) if a is not None else None

        if isinstance(n, Serve):
            self.want(self.infer(n.port, env, r), Prim("u16"), ln, r,
                      "the port of a `serve`")
            who = socket(self.c.types)
            if who is None:
                self.err(ln, f"{r.where()}: a `serve` gives each request `it`, "
                             f"a Socket. Say `use net {{ Socket }}`")
                return None
            for part in (n.body, n.els):
                self.infer(part, {**env, "it": Named(who)}, r)
            return None

        if isinstance(n, Task):
            a = self.infer(n.call, env, r)
            prev, self.expected = self.expected, a
            b = self.infer(n.els, env, r) if n.els is not None else a
            self.expected = prev
            if a is not None and b is not None \
                    and not assignable(b, a, self.c.types):
                self.err(ln, f"{r.where()}: a task has type {a} and its "
                             f"`else` has {b}; both are the value of the "
                             f"name and must agree")
            return a

        if isinstance(n, While):
            # A loop's clauses are typed HERE, with the body's environment
            # live, because they legitimately see its locals — unlike a
            # signature clause, which may not. Typing them as separate
            # regions got the scope wrong in both directions.
            self.want(self.infer(n.cond, env, r), BOOL, ln, r,
                      "`while` condition")
            was, self.in_clause = self.in_clause, True
            for inv in n.invariants:
                self.want(self.infer(inv, env, r), BOOL, ln, r,
                          "a loop `invariant`")
            if n.decreases is not None:
                d = self.infer(n.decreases, env, r)
                if d is not None and not is_int(underlying(strip(d),
                                                        self.c.types)):
                    self.err(ln, f"{r.where()}: a loop `decreases` has type "
                                 f"{d}; a measure is an integer")
            self.in_clause = was
            self.infer(n.body, env, r)
            return None

        if isinstance(n, Assign):
            return self.infer_assign(n, env, r, ln)

        if isinstance(n, Let):
            return self.infer_stmt(n, dict(env), r)

        self.err(ln, f"{r.where()}: cannot type a {type(n).__name__}")
        return None

    def infer_stmt(self, s, env, r):
        from hewast import Let, While, Assign
        if isinstance(s, Let):
            # A declared type is the expected type of the value, which
            # is what gives an empty collection literal its element
            # type. It is also checked, so the annotation cannot lie.
            want = None
            if getattr(s, "ty", None) is not None:
                want = resolve(s.ty, self.c.types, r.where(), self.errs)
            prev = self.expected
            self.expected = want
            try:
                t = self.infer(s.value, env, r)
            finally:
                self.expected = prev
            if want is not None:
                if t is not None and not assignable(t, want, self.c.types):
                    self.err(s.line, f"{r.where()}: {s.name} is declared "
                                     f"{want} but its value has type {t}")
                t = want
            if s.handler is not None:
                for vn, binds, body in s.handler:
                    e2 = dict(env)
                    for b in (binds or []):
                        nm = b[1] if isinstance(b, tuple) else b
                        e2[nm] = self.payload_type(vn, b, r, s.line)
                    at = self.infer(body, e2, r)
                    if t is None:
                        t = at
            env[s.name] = self.found[id(s)] = t
            return t
        if isinstance(s, While):
            # a loop's locals are assigned, not bound: they already exist
            return self.infer(s, env, r)
        return self.infer(s, env, r)

    def payload_type(self, variant, bind, r, line):
        """The type of a name bound by an error-handler arm."""
        owner = None
        for fn in self.c.fns.values():
            for fv in fn.fails:
                if fv.name == variant:
                    key = bind[0] if isinstance(bind, tuple) else bind
                    for f in fv.payload:
                        if f.name == key:
                            return resolve(f.ty, self.c.types,
                                           f"payload {variant}.{key}",
                                           self.errs)
                    owner = fv
        if owner is not None:
            self.err(line, f"{r.where()}: {variant} carries no field "
                           f"{bind!r}")
        return None

    def infer_bin(self, n, env, r, ln):
        a = strip(self.infer(n.l, env, r))
        op = n.op
        if op in ("&&", "||", "==>"):
            self.want(a, BOOL, ln, r, f"`{op}` operand")
            self.want(strip(self.infer(n.r, env, r)), BOOL, ln, r,
                      f"`{op}` operand")
            return BOOL
        b = strip(self.infer(n.r, env, r))
        fa, fb = (t is not None and is_float(underlying(t, self.c.types))
                  for t in (a, b))
        if (fa or fb) and op != "in":
            return self.infer_float(op, a, b, r, ln)
        if op in ("in", "==", "!=") and any(
                holds_float(t, self.c.types) for t in (a, b)):
            self.err(ln, f"{r.where()}: `{op}` on {b if op == 'in' else a}, "
                         f"which holds a float, and a NaN is not equal to "
                         f"itself. Compare the parts that matter")
            return BOOL
        if op == "in":
            if b is not None:
                bb = underlying(b, self.c.types)
                if not (isinstance(bb, App) and bb.name in ("list", "set")):
                    self.err(ln, f"{r.where()}: `in` wants a list or set on "
                                 f"the right, not {b}")
                elif a is not None and not assignable(a, bb.args[0],
                                                      self.c.types):
                    self.err(ln, f"{r.where()}: `in` compares {a} against a "
                                 f"{bb}")
            return BOOL
        if op in ("==", "!="):
            if a is not None and b is not None \
                    and not assignable(a, b, self.c.types) \
                    and not assignable(b, a, self.c.types):
                self.err(ln, f"{r.where()}: cannot compare {a} with {b}")
            return BOOL
        if op in ("<", ">", "<=", ">=") and a is not None and b is not None \
                and key_fields(strip(a), self.c.types) \
                and key_fields(strip(b), self.c.types):
            if not assignable(a, b, self.c.types) \
                    and not assignable(b, a, self.c.types):
                self.err(ln, f"{r.where()}: cannot compare {a} with {b}")
            return BOOL
        if op in ("<", ">", "<=", ">="):
            for t in (a, b):
                if t is not None and not is_int(underlying(t, self.c.types)):
                    self.err(ln, f"{r.where()}: `{op}` wants integers, "
                                 f"or records of nothing else, not {t}")
            return BOOL
        # arithmetic and bitwise
        for t in (a, b):
            if t is not None and not is_int(underlying(t, self.c.types)):
                self.err(ln, f"{r.where()}: `{op}` wants integers, not {t}")
                return None
        out = unify_num(underlying(a, self.c.types) if a else a,
                        underlying(b, self.c.types) if b else b)
        # Annotate the node with the width its result must fit. The
        # interpreter used Python integers, which never overflow, while
        # the VC generator used bitvectors, which do — so the two
        # disagreed about what a program means. The width is the fix.
        if isinstance(out, Prim) and out.name in INTS:
            n.width = INTS[out.name]
            n.signed = out.name in SIGNED
        elif out is INT_LIT:
            n.width, n.signed = 32, False
        return out

    def infer_float(self, op, a, b, r, ln):
        """Both are one width, and neither is an integer. C would widen, and
           which width a sum was done in would be nowhere in the source."""
        if a is None or b is None:
            return BOOL if op in FLOAT_COMPARE else None
        x, y = (underlying(t, self.c.types) for t in (a, b))
        if op not in FLOAT_COMPARE and op not in FLOAT_ARITH:
            self.err(ln, f"{r.where()}: `{op}` wants integers, not {a}")
            return None
        if x != y:
            f = x if is_float(x) else y
            self.err(ln, f"{r.where()}: `{op}` on {a} and {b}. Convert one, "
                         f"as `{f}(x)`; a literal is an f32 if it ends in "
                         f"`f`, and an f64 if it does not")
            return None
        return BOOL if op in FLOAT_COMPARE else x

    def infer_float_op(self, name, args, r, ln):
        """`sqrt`, `to_bits`, and a number type used to convert to it."""
        if len(args) != 1:
            self.err(ln, f"{r.where()}: {name} takes one argument")
            return None
        t = underlying(strip(args[0]), self.c.types) \
            if args[0] is not None else None
        if t is None:
            return None if name in ("sqrt", "to_bits") else Prim(name)
        if name in FLOATS:
            if t is INT_LIT or t == Prim(name) or not (
                    is_int(t) or is_float(t)):
                self.err(ln, f"{r.where()}: {name} converts a typed integer "
                             f"or a float of the other width, and is given "
                             f"{args[0]}. A literal is written `3.0"
                             f"{'f' if name == 'f32' else ''}`")
            return Prim(name)
        if not is_float(t):
            more = "" if name in ("sqrt", "to_bits") else \
                f". {args[0]} goes where {name} is wanted as it is: " \
                f"`let n: {name} = x;`" \
                if assignable(args[0], Prim(name), self.c.types) else \
                f". To narrow an integer is a construction: declare " \
                f"`type T = {name} where ..` and write `T(x)`"
            self.err(ln, f"{r.where()}: {name} wants a float, not "
                         f"{args[0]}{more}")
        if name == "sqrt":
            return t
        if name == "to_bits":
            return Prim("u64") if t == Prim("f64") else U32
        return Prim(name)

    def infer_record(self, n, env, r, ln):
        t = self.c.types.get(n.ty)
        if t is None:
            self.err(ln, f"{r.where()}: no such type {n.ty!r}")
            return None
        if t.kind != "record":
            self.err(ln, f"{r.where()}: {n.ty} is not a record type")
            return None
        if n.ty in self.hosts() and not r.is_spec and not self.in_clause:
            self.err(ln, f"{r.where()} makes a {n.ty}, and only the host can: "
                         f"{self.hosts()[n.ty]} hands them out, and what it "
                         f"promises of one is true of no other")
        given = {}
        for fname, fval in n.fields:
            want = self.field_ty.get((n.ty, fname))
            if want is None and (n.ty, fname) not in self.field_ty:
                self.err(ln, f"{r.where()}: {n.ty} has no field {fname!r}")
                continue
            given[fname] = True
            self.want(self.infer(fval, env, r), want, ln, r,
                      f"{n.ty}.{fname}")
        missing = [f.name for f in t.fields if f.name not in given]
        if missing:
            self.err(ln, f"{r.where()}: {n.ty} is built without "
                         f"{missing}. Every field or none is not a choice a "
                         f"refinement can survive")
        return Named(n.ty)

    def infer_raise(self, n, env, r, ln):
        """What it carries is what the row says, each once, as a record's
           fields are. That the row has it at all is checked with the row."""
        fn = self.c.fns.get(r.owner)
        fv = next((f for f in fn.fails if f.name == n.variant), None) \
            if fn is not None else None
        got = [(k, self.infer(v, env, r)) for k, v in n.payload]
        if fv is None:
            return
        want = {f.name: resolve(f.ty, self.c.types, "", []) for f in fv.payload}
        if sorted(k for k, _ in got) != sorted(want):
            self.err(ln, f"{r.where()}: {n.variant} is raised with "
                         f"{[k for k, _ in got]}, and carries "
                         f"{sorted(want)}")
            return
        for k, t in got:
            self.want(t, want[k], ln, r, f"{n.variant}.{k}")

    def infer_quant(self, n, env, r, ln):
        from hewast import Range
        if n.over_type:
            return BOOL
        if isinstance(n.src, Range):
            # `lo .. hi` binds an integer, not an element.
            lo = self.infer(n.src.lo, env, r)
            hi = self.infer(n.src.hi, env, r)
            for t in (lo, hi):
                if t is not None and not is_int(underlying(t, self.c.types)):
                    self.err(ln, f"{r.where()}: a range needs integer "
                                 f"bounds, not {t}")
            e2 = dict(env)
            e2[n.var] = unify_num(underlying(lo, self.c.types) if lo else lo,
                                  underlying(hi, self.c.types) if hi else hi)
            pt = self.infer(n.pred, e2, r)
            self.want(pt, BOOL, ln, r, f"`{n.kind}` predicate")
            if n.kind in ("the", "one", "count"):
                self.err(ln, f"{r.where()}: `{n.kind}` over a range is not "
                             f"supported; use `all` or `any`")
            return BOOL
        src = underlying(strip(self.infer(n.src, env, r)), self.c.types)
        elem = None
        if src is not None:
            if isinstance(src, App) and src.name in ("list", "set"):
                elem = src.args[0]
            else:
                self.err(ln, f"{r.where()}: `{n.kind}` quantifies over a list "
                             f"or set, not {src}")
        e2 = dict(env)
        e2[n.var] = elem
        pt = self.infer(n.pred, e2, r)
        if n.kind == "the":
            self.want(pt, BOOL, ln, r, "`the` predicate")
            return elem                       # the witness, not a bool
        if n.kind == "count":
            self.want(pt, BOOL, ln, r, "`count` predicate")
            return U32
        self.want(pt, BOOL, ln, r, f"`{n.kind}` predicate")
        return BOOL

    def infer_match(self, n, env, r, ln):
        from hewast import Name as _N
        s = underlying(strip(self.infer(n.scrut, env, r)), self.c.types)
        out = None
        for vn, binds, body in n.arms:
            e2 = dict(env)
            payload = self.variant_payload.get(vn, [])
            for i, b in enumerate(binds or []):
                nm = b[1] if isinstance(b, tuple) else b
                slot = b[0] if isinstance(b, tuple) else b
                idx = int(slot[1:]) if isinstance(slot, str) \
                    and slot.startswith("_") and slot[1:].isdigit() else i
                e2[nm] = payload[idx] if idx < len(payload) else None
            t = self.infer(body, e2, r)
            both = common(out, t, self.c.types)
            if both is None and t is not None:
                self.err(ln, f"{r.where()}: match arms have types {out} and "
                             f"{t}, which do not agree")
            else:
                out = both
        return out

    def infer_assign(self, n, env, r, ln):
        from hewast import Name as _N, FieldGet, Index
        val = self.infer(n.value, env, r)
        t = n.target
        self.keep_off(t, "writes to", env, r, ln)
        if isinstance(t, _N):
            if t.id not in env:
                self.err(ln, f"{r.where()}: assignment to {t.id!r}, which is "
                             f"not in scope")
                return None
            self.want(val, env[t.id], ln, r, f"assignment to {t.id}")
            return val
        if isinstance(t, FieldGet):
            o = underlying(strip(self.infer(t.obj, env, r)), self.c.types)
            if isinstance(o, Named):
                self.assign_target[id(n)] = o.name
                key = (o.name, t.name)
                if key not in self.field_ty:
                    self.err(ln, f"{r.where()}: {o.name} has no field "
                                 f"{t.name!r}")
                    return None
                self.want(val, self.field_ty[key], ln, r,
                          f"assignment to {o.name}.{t.name}")
                return val
            if o is not None:
                self.err(ln, f"{r.where()}: {o} is not a record")
            return None
        self.err(ln, f"{r.where()}: that is not an assignable place")
        return None

    def infer_call(self, n, env, r, ln):
        from hewast import Name as _N, FieldGet
        if isinstance(n.fn, FieldGet) and isinstance(n.fn.obj, _N):
            name = f"{n.fn.obj.id}.{n.fn.name}"
            if name in self.fn_sig:
                return self.check_args(name, n, env, r, ln)
            self.err(ln, f"{r.where()}: no such operation {name}")
            return None
        if not isinstance(n.fn, _N):
            self.err(ln, f"{r.where()}: that is not a callable name")
            return None
        name = n.fn.id
        args = [self.infer(a, env, r) for a in n.args]

        if name == "__list":
            if not args:
                want = underlying(strip(self.expected), self.c.types) \
                    if self.expected is not None else None
                if isinstance(want, App) and want.name in ("list", "set",
                                                           *MAPS):
                    # Which it is, for whoever runs it. An empty one says
                    # nothing of itself.
                    n.makes = want.name
                    return self.expected
                self.err(ln, f"{r.where()}: an empty list literal has no "
                             f"element type. Write it at the binding, as "
                             f"`let xs: list<T> = []`")
                return None
            elem = next((a for a in args if a is not None and a is not INT_LIT),
                        args[0])
            for a in args:
                if a is not None and not assignable(a, elem, self.c.types):
                    self.err(ln, f"{r.where()}: a list literal mixes {elem} "
                                 f"and {a}")
            return App("list", (elem or INT_LIT,))
        if name == "set":
            if not args:
                self.err(ln, f"{r.where()}: an empty set has no element type")
                return None
            return App("set", (args[0] or INT_LIT,))
        if name in MAP_OPS:
            return self.infer_map_op(name, args, r, ln)
        if name in FLOAT_OPS:
            return self.infer_float_op(name, args, r, ln)
        if name in BUILTIN_SIGS:
            sig = BUILTIN_SIGS[name]
            if name in ("len", "empty"):
                a = underlying(strip(args[0]) if args else None, self.c.types)
                if len(args) != 1:
                    self.err(ln, f"{r.where()}: {name} takes one argument")
                elif a is not None and not (
                        (isinstance(a, App) and a.name in ("list", "set", *MAPS))
                        or a == STR):
                    self.err(ln, f"{r.where()}: {name} wants a list, set, map "
                                 f"or string, not {a}")
                return U32 if name == "len" else BOOL
            given = args
            if name == "scatter" and len(args) == 3 and args[1] is not None \
                    and key_fields(strip(args[1]), self.c.types):
                given = [args[0], Prim("u64"), args[2]]     # any sort of key
            ret, _ = instantiate(sig, given, self.c.types)
            if ret is None:
                self.err(ln, f"{r.where()}: {name} does not accept "
                             f"({', '.join(str(a) for a in args)})")
                return None
            return ret
        if name in self.c.types:
            return Named(name)                      # a refinement cast
        if name in self.variant_payload:
            want = self.variant_payload[name]
            if len(args) != len(want):
                self.err(ln, f"{r.where()}: variant {name} takes "
                             f"{len(want)} argument(s), given {len(args)}")
            else:
                for a, w in zip(args, want):
                    self.want(a, w, ln, r, f"variant {name}")
            return Named(self.c.variant_owner[name])
        if name in self.fn_sig:
            return self.check_args(name, n, env, r, ln)
        self.err(ln, f"{r.where()} calls {name!r}, which is not declared.\n"
                     f"        A host-provided function is declared with a "
                     f"signature and no body, so the trusted surface is in "
                     f"the source")
        return None

    def infer_map_op(self, name, args, r, ln):
        """What each takes is what its map has: these are for any key and
           any value, which a signature here could not say of two types."""
        takes, gives = MAP_OPS[name]
        if len(args) != len(takes):
            self.err(ln, f"{r.where()}: {name} takes {len(takes)} "
                         f"argument(s), given {len(args)}")
            return None
        if args[0] is None:
            return None
        m = underlying(strip(args[0]), self.c.types)
        if not (isinstance(m, App) and m.name in MAPS):
            self.err(ln, f"{r.where()}: {name} wants a map or an ordered, "
                         f"not {args[0]}")
            return None
        if name in ORDER_OPS and m.name != "ordered":
            self.err(ln, f"{r.where()}: a map has no order, so {name} has no "
                         f"answer. Make it an ordered<{m.args[0]}, "
                         f"{m.args[1]}>")
            return None
        is_ = {"m": m, "k": m.args[0], "v": m.args[1], "bool": BOOL,
               "ks": App("list", (m.args[0],))}
        for a, w in list(zip(args, takes))[1:]:
            self.want(a, is_[w], ln, r, f"a {'key' if w == 'k' else 'value'} "
                                        f"given to {name}")
        return is_[gives]

    def check_args(self, name, n, env, r, ln):
        params, ret = self.fn_sig[name]
        if len(n.args) != len(params):
            self.err(ln, f"{r.where()}: {name} takes {len(params)} "
                         f"argument(s), given {len(n.args)}")
            return ret
        for a, p in zip(n.args, params):
            got = self.infer(a, env, r)
            self.want(got, p, ln, r, f"{name} argument")
            if isinstance(p, Ref) and p.mut and got is not None:
                self.check_lent(name, a, got, p, env, r, ln)
                self.keep_off(a, f"lends {name}", env, r, ln)
        return ret

    def hosts(self):
        """The linear types whose values only the host makes, and what makes
           each. Its promises speak of their fields, so a program that could
           write one could say that a thousand corners were sent. Law 4."""
        if self.made is None:
            self.made = {}
            for f in self.c.fns.values():
                if f.body is None and f.ret is not None:
                    t = strip(self.fn_sig[f.name][1])
                    d = self.c.types.get(t.name) \
                        if isinstance(t, Named) else None
                    if d is not None and d.linear:
                        self.made.setdefault(d.name, f.name)
        return self.made

    def keep_off(self, place, does, env, r, ln):
        """No part of what the host keeps is anybody else's to write."""
        from hewast import FieldGet, Index
        while isinstance(place, (FieldGet, Index)):
            place = place.obj
            t = strip(self.infer(place, env, r))
            if isinstance(t, Named) and t.name in self.hosts():
                self.err(ln, f"{r.where()} {does} part of a {t.name}. It says "
                             f"what the host has, so only a function with no "
                             f"body may change it")
                return

    def given_back(self):
        """The types that a discharge written in hew may be handed a value
           of, or of what holds one."""
        if self.held is None:
            seen, todo = set(), [
                Named(d.name) for d in self.c.types.values() if d.linear
                and getattr(self.c.fns.get(d.discharge), "body", None)
                is not None]
            while todo:
                t = strip(todo.pop())
                if isinstance(t, App):
                    todo += t.args
                if not isinstance(t, Named) or t.name in seen \
                        or t.name not in self.c.types:
                    continue
                seen.add(t.name)
                d = self.c.types[t.name]
                if d.kind == "alias":
                    todo.append(resolve(d.base, self.c.types, "", []))
                todo += [self.field_ty[(d.name, f.name)] for f in d.fields]
                todo += [resolve(f.ty, self.c.types, "", [])
                         for _, payload in d.variants for f in payload]
            self.held = seen
        return self.held

    def check_lent(self, name, a, got, p, env, r, ln):
        """Whoever is lent part of a value may break its `where` and mend it
           before the end, and nobody can tell, unless a deadline comes
           between and the discharge is handed it as it is. That was proved
           on the `where`."""
        from hewast import FieldGet, Index
        if not self.given_back():
            return

        def broken(t, until=None):
            t = strip(t)
            while isinstance(t, Named) and t != until \
                    and t.name in self.c.types:
                d = self.c.types[t.name]
                if d.where and d.name in self.given_back():
                    yield d.name
                if d.kind != "alias":
                    return
                t = resolve(d.base, self.c.types, "", [])
        lost = list(broken(got, strip(p)))
        while isinstance(a, (FieldGet, Index)):
            a = a.obj
            lost += broken(self.infer(a, env, r))
        if lost:
            self.err(ln, f"{r.where()}: {name} is lent part of a {lost[0]}, "
                         f"and could break its `where` until it returns. A "
                         f"deadline before then would discharge it so. Lend "
                         f"the whole {lost[0]}, or write to it here")

    def linear_reachable(self, t, seen=None):
        """Every linear type reachable from a type, through fields and
           containers. `owned` could only see the top level before, so a
           Socket inside a Conn was owned by nobody — review 3, finding 6,
           which needed types to fix properly rather than at run time."""
        seen = seen if seen is not None else set()
        out = set()
        t = underlying(strip(t) if t is not None else None, self.c.types)
        if holds(t):
            return out                  # it is its task's to discharge
        if isinstance(t, App):
            for a in t.args:
                out |= self.linear_reachable(a, seen)
            return out
        if not isinstance(t, Named) or t.name in seen:
            return out
        seen.add(t.name)
        d = self.c.types.get(t.name)
        if d is None:
            return out
        if d.linear:
            out.add(t.name)
        for f in d.fields:
            out |= self.linear_reachable(self.field_ty.get((t.name, f.name)),
                                         seen)
        for _, payload in d.variants:
            for pf in payload:
                out |= self.linear_reachable(
                    resolve(pf.ty, self.c.types, "", []), seen)
        return out

    def want(self, got, expect, ln, r, what):
        if got is None or expect is None:
            return
        if not assignable(got, expect, self.c.types):
            to = strip(expect)
            more = ""
            if is_int(got) and refined(to, self.c.types) is not None:
                more = f": write `{to}(..)`"
            elif is_int(got) and isinstance(to, Prim) and is_int(to):
                more = f": declare `type T = {to} where ..` and write `T(..)`"
            self.err(ln, f"{r.where()}: {what} has type {got}, expected "
                         f"{expect}{more}")
