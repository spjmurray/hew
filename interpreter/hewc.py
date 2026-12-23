#!/usr/bin/env python3
"""hew — the C backend.

    python3 interpreter/hewc.py FILE.hew FN OUT      compile FN and what it calls
    OUT ARGS...                                      run it

`fn main() -> u8` prints nothing but what it writes, and its result is the
exit status. Any other entry point prints its result.

If OUT ends in `.c` the C is written and not compiled.

Only a program whose every obligation is PROVED is compiled, and that is
why no check is emitted: each contract, bound, overflow and measure was
settled before this file ran. The one exception is the entry function's
`requires`. Its arguments come from outside, where nobody proved
anything, so they are checked on the way in.

What cannot be compiled is refused by name. It is never approximated.

Values are values (law 11). A type holding a list owns heap storage, and
`own` below is the only place a copy is decided on. Storage belongs to a
local or a temporary, all of which live at function scope, so a loop
that rebinds a list reuses its buffer. Two copies are skipped because
nothing can observe them: a temporary is moved, and `xs = append(xs, e)`
writes in place.
"""
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hewast import (Assign, Bin, Block, Call, FieldGet, FnDecl,     # noqa: E402
                    If, Index, Let, Lit, Match, Name, RecordLit, Return,
                    Un, While, at)
from hewmod import ModuleError, program, standard                             # noqa: E402
from hewrun import Interp, root, walk                                   # noqa: E402
from hewtype import (App, INTS, Named, Prim, Ref, SIGNED,           # noqa: E402
                     TypeChecker, resolve, strip, underlying)

U32, BOOL = Prim("u32"), Prim("bool")
CC = ["cc", "-O3", "-march=native", "-std=gnu11"]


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
    def __init__(self, c, ty):
        self.c, self.ty = c, ty


class Val:
    """A C expression and its hew type. `temp` marks an owned temporary,
       whose storage may be taken. `place` marks one that can be lent.
       `lits` is every value it could hold, when all are literals: it has
       no width of its own yet, exactly as one literal has none."""
    def __init__(self, c, ty, temp=False, place=False, lits=None):
        self.c, self.ty, self.temp, self.place = c, ty, temp, temp or place
        self.lits = [ty] if type(ty) is int else lits


class Emitter:
    def __init__(self, decls, checker, path):
        self.path = path
        self.types = checker.types
        self.checker = checker
        self.fns = {d.name: d for d in decls if isinstance(d, FnDecl)}
        interp = Interp(decls, path)
        self.written, self.writes = interp.written, interp.writes
        self.tc = TypeChecker(checker)
        self.structs, self.struct_c = {}, []
        self.fn_c, self.done, self.protos = [], {}, []
        self.line = 0

    def refuse(self, why):
        raise Refused(f"{at(self.path, self.line)}: cannot compile {why}")

    # ── types
    def norm(self, t):
        if type(t) is int:
            return t
        t = underlying(strip(t), self.types)
        return App(t.name, tuple(self.norm(a) for a in t.args)) \
            if isinstance(t, App) else t

    def fields(self, t):
        return [(f.name, self.norm(self.tc.field_ty[(t.name, f.name)]))
                for f in self.types[t.name].fields]

    def owning(self, t):
        """Does a value of this type hold heap storage?"""
        t = self.norm(t)
        if isinstance(t, App):
            return True
        return isinstance(t, Named) and any(self.owning(p)
                                            for p in self.parts(t))

    def variants(self, t):
        """[(variant, [payload types])], in order. A tag is a position."""
        return [(vn, [self.norm(p) for p in self.tc.variant_payload[vn]])
                for vn, _ in self.types[t.name].variants]

    def parts(self, t):
        """The types a value of this type is made of."""
        if isinstance(t, App):
            return [self.norm(a) for a in t.args]
        if not isinstance(t, Named):
            return []
        if self.types[t.name].kind == "sum":
            return [p for _, ps in self.variants(t) for p in ps]
        return [f for _, f in self.fields(t)]

    def within_itself(self, t):
        """Can a value of this type hold another?"""
        seen, todo = set(), self.parts(t)
        while todo:
            p = todo.pop()
            if p == t:
                return True
            if p not in seen:
                seen.add(p)
                todo += self.parts(p)
        return False

    def ctype(self, t):
        t = self.norm(concrete(t))
        if isinstance(t, Prim):
            if t == BOOL:
                return "bool"
            if t.name in INTS:
                return ("int" if signed(t) else "uint") + f"{INTS[t.name]}_t"
            self.refuse(f"the type {t}")
        if t in self.structs:
            return self.structs[t]
        if self.within_itself(t):
            self.refuse(f"{t}, a type that contains itself")
        if isinstance(t, Named):
            d = self.types[t.name]
            if d.kind == "sum" and not d.linear:
                return self.sum_type(t)
            if d.kind != "record" or d.linear:
                self.refuse(f"{t}: only plain records and sums are supported")
            fs = [(self.ctype(ft), fn, ft) for fn, ft in self.fields(t)]
            name = self.structs[t] = f"R{len(self.structs)}"
            body = " ".join(f"{c} m_{f};" for c, f, _ in fs) or "char none;"
            self.struct_c.append(
                f"typedef struct {{ {body} }} {name};   // {t}")
            if self.owning(t):
                own = [(f, c) for c, f, ft in fs if self.owning(ft)]
                rest = [f for c, f, ft in fs if not self.owning(ft)]
                self.struct_c.append(
                    f"static void {name}_free({name} *a) {{ "
                    + " ".join(f"{c}_free(&a->m_{f});" for f, c in own) + " }\n"
                    f"static void {name}_copy({name} *a, const {name} *b) {{ "
                    + " ".join([f"{c}_copy(&a->m_{f}, &b->m_{f});"
                                for f, c in own]
                               + [f"a->m_{f} = b->m_{f};" for f in rest]) + " }")
            show = f'printf("{t} {{");'
            for i, (c, f, ft) in enumerate(fs):
                show += f' printf("{", " if i else ""}{f}: ");' \
                        + self.show(f"a->m_{f}", ft)
            self.struct_c.append(f"static void {name}_show(const {name} *a) "
                                 f"{{ {show} printf(\"}}\"); }}")
            return name
        if isinstance(t, App) and t.name == "list":
            et = self.norm(t.args[0])
            e = self.ctype(et)
            name = self.structs[t] = f"L{len(self.structs)}"
            deep = self.owning(et)
            free = f"for (uint32_t i = 0; i < a->cap; i++) {e}_free(&a->at[i]);" \
                if deep else ""
            copy = f"for (uint32_t i = 0; i < b->len; i++) " \
                   f"{e}_copy(&a->at[i], &b->at[i]);" if deep else \
                   f"if (b->len) memcpy(a->at, b->at, b->len * sizeof({e}));"
            self.struct_c.append(f"""\
typedef struct {{ {e} *at; uint32_t len, cap; }} {name};   // {t}
static void {name}_free({name} *a) {{ {free} free(a->at); }}
static void {name}_room({name} *a, uint32_t n) {{
    if (n <= a->cap) return;
    a->at = hew_grow(a->at, &a->cap, n, sizeof({e}), {int(deep)});
}}
static inline void {name}_copy({name} *a, const {name} *b) {{
    if (a == b) return;
    {name}_room(a, b->len);
    {copy}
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
            return name
        self.refuse(f"the type {t}")

    def sum_type(self, t):
        """A tag and a union. All zeroes is the first variant holding
           nothing, so a slot that will hold a sum starts as an empty one."""
        vs = [(vn, ps, [self.ctype(p) for p in ps])
              for vn, ps in self.variants(t)]
        name = self.structs[t] = f"S{len(self.structs)}"
        union = " ".join("struct { " + " ".join(
            f"{c} m{i};" for i, c in enumerate(cs)) + f" }} v{k};"
            for k, (_, _, cs) in enumerate(vs) if cs)
        self.struct_c.append(f"typedef struct {{ uint32_t tag; "
                             + f"union {{ {union} }} u; " * bool(union)
                             + f"}} {name};   // {t}")

        def cases(line, only=lambda p: True):
            """A `switch` doing `line` to each payload that needs it."""
            out = ""
            for k, (_, ps, cs) in enumerate(vs):
                do = " ".join(line(c, f"u.v{k}.m{i}", p)
                              for i, (p, c) in enumerate(zip(ps, cs))
                              if only(p))
                out += f"case {k}: {do} break; " if do else ""
            return f"switch (a->tag) {{ {out}default: break; }}"
        if self.owning(t):
            free = cases(lambda c, f, p: f"{c}_free(&a->{f});", self.owning)
            copy = cases(lambda c, f, p: f"{c}_copy(&a->{f}, &b->{f});"
                         if self.owning(p) else f"a->{f} = b->{f};")
            self.struct_c.append(f"""\
static void {name}_free({name} *a) {{ {free} }}
static void {name}_copy({name} *a, const {name} *b) {{
    if (a == b) return;
    if (a->tag != b->tag) {{ {name}_free(a); *a = ({name}){{0}}; }}
    a->tag = b->tag;
    {copy}
}}""")
        self.struct_c.append(f"static void {name}_show(const {name} *a) {{ "
                             + self.show_sum(vs, "a->tag", "a->u.v{}.m{}")
                             + " }")
        return name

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
        return f"{self.ctype(t)}_show(&{c});"

    # ── emission
    def emit(self, s):
        self.out.append(s)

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
            self.emit(f"{{ {c} s = {dst}; {dst} = {v.c}; {v.c} = s; }}")
        else:
            self.emit(f"{self.ctype(t)}_copy(&{dst}, &{v.c});")

    def impure(self, n):
        """May evaluating this write something another operand reads?"""
        return any(isinstance(x, Assign) or
                   (isinstance(x, Call) and isinstance(x.fn, Name)
                    and any(p.ty.name.startswith("&mut")
                            for p in getattr(self.fns.get(x.fn.id),
                                             "params", ())))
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
            self.refuse("a string")
        if isinstance(n, Name):
            if n.id in self.env:
                v = self.env[n.id]
                return Val(v.c, v.ty, place=True)
            if n.id in self.tc.variant_payload:
                return self.variant(n.id, [])
            self.refuse(f"the name {n.id}")
        if isinstance(n, Un):
            if n.op == "-" and isinstance(n.e, Lit):
                return self.lit(-n.e.value)
            if n.op == "!":
                return Val(f"(!{self.expr(n.e).c})", BOOL)
            self.refuse("unary `-` on anything but a literal")
        if isinstance(n, Bin):
            return self.binop(n)
        if isinstance(n, FieldGet):
            o = self.expr(n.obj)
            ty = dict(self.fields(self.norm(o.ty)))[n.name]
            return Val(f"{o.c}.m_{n.name}", ty, place=o.place)
        if isinstance(n, Index):
            o, k = self.exprs([n.obj, n.key])
            return Val(f"{o.c}.at[{k.c}]", self.norm(o.ty).args[0],
                       place=o.place)
        if isinstance(n, RecordLit):
            vs = self.exprs([e for _, e in n.fields])
            ty = Named(n.ty)
            self.ctype(ty)
            t = self.fresh(ty)
            for (f, _), v in zip(n.fields, vs):
                self.own(f"{t}.m_{f}", v, self.tc.field_ty[(n.ty, f)])
            return Val(t, ty, True)
        if isinstance(n, Block):
            return self.block(n, True)
        if isinstance(n, If):
            return self.if_(n, True)
        if isinstance(n, Match):
            return self.match(n, True)
        if isinstance(n, Return):
            return self.expr(n.e)
        if isinstance(n, Assign):
            return self.assign(n)
        if isinstance(n, Call):
            return self.call(n)
        self.refuse(f"`{type(n).__name__.lower()}`")

    def lit(self, v):
        concrete(v)
        if v == -(1 << 63):
            return Val("INT64_MIN", v)
        c = f"{v}" if abs(v) < 1 << 31 else \
            f"{v}LL" if abs(v) < 1 << 63 else f"{v}ULL"
        return Val(f"({c})" if v < 0 else c, v)

    def wide(self, v):
        return f"(__int128){v.c}"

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
            return Val(f"({self.wide(a)} {op} {self.wide(b)})", BOOL)
        ty = join(ta, tb)
        c = self.ctype(ty)
        if op in ("&", "|", "^"):
            if not same or signed(ty):
                self.refuse(f"`{op}` on signed operands")
            return Val(f"(({c})({a.c} {op} {b.c}))", ty)
        if op in ("/", "%") and signed(ty):
            # The lowest value over -1 has no answer in its own width.
            w = "int64_t" if INTS[ty.name] < 64 and same and typed \
                else "__int128"
            return Val(f"(({c})(({w}){a.c} {op} ({w}){b.c}))", ty)
        if same and typed:
            return Val(f"(({c})(({c}){a.c} {op} ({c}){b.c}))", ty)
        return Val(f"(({c})({self.wide(a)} {op} {self.wide(b)}))", ty)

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
            for i, s in enumerate(n.stmts):
                v = self.stmt(s, want and i == len(n.stmts) - 1)
            if want and v is None:
                self.refuse("a block with no value where one is needed")
            return v
        return self.scoped(go)

    def if_(self, n, want):
        c = self.expr(n.cond)
        if want and n.els is None:
            self.refuse("the value of an `if` with no `else`")
        t, tside = self.capture(lambda: self.arm(n.then, want))
        e, eside = self.capture(lambda: self.arm(n.els, want)) \
            if n.els is not None else (None, [])
        dst = self.settle([(t, tside), (e, eside)]) if want else None
        self.emit(f"if ({c.c}) {{")
        self.out += tside
        if n.els is not None:
            self.emit("} else {")
            self.out += eside
        self.emit("}")
        return dst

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
        if self.owning(ty):
            self.emit(f"{c}_free(&{t}); {t} = ({c}){{0}};")
        self.emit(f"{t}.tag = {k};")
        for i, (v, p) in enumerate(zip(vs, self.tc.variant_payload[name])):
            self.own(f"{t}.u.v{k}.m{i}", v, p)
        return Val(t, ty, True)

    def match(self, n, want):
        """A binder is a value of its own. Copying is skipped where nothing
           can tell: neither it nor what it came from is written while it is
           in scope, so it is read where it lies."""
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
                lambda: self.match_arm(vn, binds, body, m, order, src, want))))
            if vn == "_":
                break
        dst = self.settle([(a, side) for _, a, side in arms]) if want else None
        self.emit(f"{{ const {c} *{m} = &{v.c}; switch ({m}->tag) {{")
        for i, (vn, _, side) in enumerate(arms):
            # The arms are exhaustive, so the last needs no test.
            self.emit(f"case {order.index(vn)}: {{" if i < len(arms) - 1
                      else "default: {")
            self.out += side
            self.emit("break; }")
        self.emit("} }")
        return dst

    def match_arm(self, vn, binds, body, m, order, src, want):
        def go():
            written = self.writes(body)
            for (_, nm), (i, p) in zip(binds, enumerate(
                    self.tc.variant_payload.get(vn, ()))):
                at_ = Val(f"{m}->u.v{order.index(vn)}.m{i}", strip(p))
                if not self.owning(p) or nm in written or \
                        isinstance(src, Name) and src.id in written:
                    self.ctype(p)
                    own = self.fresh(p, "v_" + nm)
                    self.own(own, at_, p)
                    at_ = Val(own, strip(p))
                self.env[nm] = Local(at_.c, at_.ty)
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
        if isinstance(s, Match):
            return self.match(s, want)
        if isinstance(s, Block):
            return self.block(s, want)
        v = self.expr(s)
        return v

    def let(self, s):
        if s.handler is not None:
            self.refuse("an error handler")
        if s.ty is not None:
            ty = resolve(s.ty, self.types, "", [])
        if isinstance(s.value, Call) and s.ty is not None \
                and isinstance(s.value.fn, Name) \
                and s.value.fn.id == "__list" and not s.value.args:
            self.ctype(ty)
            v = Val(self.fresh(ty), ty, True)
            self.emit(f"{v.c}.len = 0;")
        else:
            v = self.expr(s.value)
        if s.ty is not None:
            pass
        elif type(v.ty) is int:
            ty = self.local_type(s, v.ty)
        else:
            ty = strip(v.ty)
        self.ctype(ty)
        c = self.fresh(ty, "v_" + s.name)
        self.own(c, v, ty)
        local = self.env[s.name] = Local(c, ty)
        local.let = s
        return Val(c, ty)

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

    def while_(self, n):
        c, side = self.capture(lambda: self.expr(n.cond))
        self.emit("HEW_SAFEPOINT();")
        if side:
            self.emit("for (;;) {")
            self.out += side
            self.emit(f"if (!{c.c}) break;")
        else:
            self.emit(f"while ({c.c}) {{")
        self.block(n.body, False)
        self.emit("HEW_SAFEPOINT(); }")

    def assign(self, n):
        t = n.target
        grow = self.append_in_place(n)
        if grow is not None:
            return grow
        if self.impure(t):
            self.refuse("an assignment whose target has side effects")
        v = self.expr(n.value)
        dst = self.expr(t)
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
        """`xs = append(xs, e)`: the old list is dead, so it is reused."""
        v = n.value
        if not (isinstance(v, Call) and isinstance(v.fn, Name)
                and v.fn.id == "append" and same_place(n.target, v.args[0])):
            return None
        if self.impure(v.args[1]):
            self.refuse("an `append` whose element has side effects")
        e = self.expr(v.args[1])
        dst = self.expr(n.target)
        self.push(dst, e)
        return dst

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
        if name in self.types:              # a refinement, already proved
            # So is that the value fits, which makes this the one place a
            # number may be narrowed.
            if not is_num(self.norm(vs[0].ty)):
                return Val(vs[0].c, Named(name), vs[0].temp)
            return Val(f"(({self.ctype(Named(name))}){vs[0].c})", Named(name))
        if name == "len" and isinstance(self.norm(vs[0].ty), App):
            return Val(f"{vs[0].c}.len", U32)
        if name == "empty" and isinstance(self.norm(vs[0].ty), App):
            return Val(f"({vs[0].c}.len == 0)", BOOL)
        if name == "append":
            t = self.fresh(vs[0].ty)
            self.own(t, vs[0], vs[0].ty)
            dst = Val(t, vs[0].ty, True)
            self.push(dst, vs[1])
            return dst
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
        self.refuse(f"a call to `{name}`")

    def call_fn(self, fn, n):
        params, ret = self.tc.fn_sig[fn.name]
        cname = self.function(fn)
        vs = self.exprs(n.args, {i for i, p in enumerate(params)
                                 if isinstance(p, Ref) and p.mut})
        args = []
        for v, p in zip(vs, params):
            self.holds(p, v)
            byref = (isinstance(p, Ref) and p.mut) or self.owning(p)
            if byref and not v.place:
                self.refuse("lending the value of an expression. Bind it first")
            if byref and is_num(self.norm(p)) \
                    and self.norm(v.ty) != self.norm(p):
                self.refuse(f"lending a {v.ty} as a {p}")
            args.append(f"&{v.c}" if byref else v.c)
        t = self.fresh(ret)
        call = f"{cname}({', '.join(args)})"
        if self.owning(ret):
            self.emit(f"{self.ctype(ret)}_free(&{t});")
        self.emit(f"{t} = {call};")
        return Val(t, ret, True)

    # ── functions
    def function(self, fn):
        if fn.name in self.done:
            return self.done[fn.name]
        saved = {k: self.__dict__.get(k) for k in
                 ("out", "vars", "env", "n", "lets", "again", "line")}
        self.line = fn.line
        if fn.body is None:
            return self.host(fn)
        if fn.fails:
            self.refuse(f"{fn.name}, which can fail")
        if self.checker.recursive(fn.name):
            self.refuse(f"{fn.name}, which is recursive")
        safe = re.sub(r"[^A-Za-z0-9]", "_", fn.name)
        name = self.done[fn.name] = f"f{len(self.done)}_{safe}"
        params, ret = self.tc.fn_sig[fn.name]
        self.lets = {}
        while True:
            self.out, self.vars, self.env, self.n = [], [], {}, 0
            self.again = False
            sig, written = [], self.written(fn)
            for p, t in zip(fn.params, params):
                c = self.ctype(t)
                mut = isinstance(t, Ref) and t.mut
                if mut:
                    sig.append(f"{c} *restrict p_{p.name}")
                    self.env[p.name] = Local(f"(*p_{p.name})", strip(t))
                elif self.owning(t):
                    sig.append(f"const {c} *p_{p.name}")
                    place = f"(*p_{p.name})"
                    if p.name in written:
                        v = Val(place, strip(t))
                        place = self.fresh(strip(t), "v_" + p.name)
                        self.own(place, v, v.ty)
                    self.env[p.name] = Local(place, strip(t))
                else:
                    sig.append(f"{c} p_{p.name}")
                    self.env[p.name] = Local(f"p_{p.name}", strip(t))
            v = self.block(fn.body, True)
            rc = self.ctype(ret)
            self.vars.append(("result", self.norm(ret)))
            # A local is dead once returned, so it is moved, not copied.
            if any(v.c == c for c, _ in self.vars):
                v.temp = True
            self.own("result", v, ret)
            if not self.again:
                break
        head = f"static {rc} {name}({', '.join(sig) or 'void'})"
        lines = [f"    {self.ctype(t)} {c}{' = {0}' if self.owning(t) else ''};"
                 for c, t in self.vars]
        lines += ["    " + s for s in self.out]
        lines += [f"    {self.ctype(t)}_free(&{c});" for c, t in self.vars
                  if self.owning(t) and c != "result"]
        self.fn_c.append(f"{head} {{\n" + "\n".join(lines)
                         + "\n    return result;\n}")
        self.__dict__.update(saved)
        return name

    def host(self, fn):
        """The C for a function the standard library declares. Any other
           body-less function has no implementation here, so is refused."""
        which = standard(fn)
        if which not in HOST:
            self.refuse(f"{fn.name}, which has no body")
        name = self.done[fn.name] = f"f{len(self.done)}_" \
            + which.replace(".", "_")
        params, _ = self.tc.fn_sig[fn.name]
        self.fn_c.append(HOST[which].replace("NAME", name)
                         .replace("LIST", self.ctype(params[0])))
        return name

    def main(self, name):
        fn = self.fns.get(name)
        if fn is None:
            raise Refused(f"{self.path}: no such function {name!r}")
        self.line = fn.line
        cname = self.function(fn)
        params, ret = self.tc.fn_sig[name]
        self.out, self.vars, self.env, self.n = [], [], {}, 0
        self.lets, self.again = {}, False
        self.ctype(ret)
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
        lent = ["&" * self.owning(p) + c for c, p in zip(args, params)]
        rc = self.ctype(ret)
        self.emit("hew_deadline();")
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
        decl = [f"    {self.ctype(t)} {c}{' = {0}' if self.owning(t) else ''};"
                for c, t in self.vars]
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
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <unistd.h>

static _Atomic int hew_stop;

__attribute__((noreturn, cold)) static void hew_die(const char *why) {
    fprintf(stderr, "runtime error: %s\n", why);
    exit(1);
}
__attribute__((noreturn, cold)) static void hew_interrupted(void) {
    hew_die("interrupted: the deadline passed at a back-edge");
}
#ifdef HEW_NO_SAFEPOINT
#define HEW_SAFEPOINT() ((void)0)
#else
#define HEW_SAFEPOINT() do { if (__builtin_expect(atomic_load_explicit( \
    &hew_stop, memory_order_relaxed), 0)) hew_interrupted(); } while (0)
#endif
static void hew_alarm(int s) { (void)s; atomic_store(&hew_stop, 1); }
static void hew_deadline(void) {
    const char *e = getenv("HEW_DEADLINE_MS");
    if (!e) return;
    long ms = atol(e);
    if (ms <= 0) hew_die("HEW_DEADLINE_MS is not a positive number");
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
// A slot that will hold a list starts as an empty one, which is all zeroes.
__attribute__((unused)) static void *hew_grow(
        void *p, uint32_t *cap, uint32_t n, size_t size, int zero) {
    uint64_t want = (uint64_t)*cap * 2;
    if (want < n) want = n;
    if (want > UINT32_MAX) want = UINT32_MAX;
    p = realloc(p, want * size);
    if (!p) hew_die("out of memory");
    if (zero) memset((char *)p + *cap * size, 0, (want - *cap) * size);
    *cap = (uint32_t)want;
    return p;
}
"""


# What `std/` declares and does not define.
HOST = {
    "io.read": r"""static uint32_t NAME(LIST *restrict a, uint32_t max) {
    LIST_room(a, a->len + max);
    ssize_t n;
    do n = read(0, a->at + a->len, max < 1u << 30 ? max : 1u << 30);
    while (n < 0 && errno == EINTR && !hew_stop);
    if (n < 0) hew_die("cannot read standard input");
    a->len += (uint32_t)n;
    return (uint32_t)n;
}""",
    "io.write": r"""static bool NAME(const LIST *a, uint32_t from, uint32_t to) {
    while (from < to) {
        ssize_t n = write(1, a->at + from, to - from);
        if (n < 0 && errno == EINTR && !hew_stop) continue;
        if (n < 0) hew_die("cannot write standard output");
        from += (uint32_t)n;
    }
    return true;
}""",
}


def compile_c(path, entry):
    """The C for `entry`, or Refused."""
    decls, checker = program(path)
    if checker.errors:
        raise Refused("\n".join(checker.errors))
    from hew import unproved
    bad = unproved(path, checker)
    if bad:
        raise Refused("not proved, so not compiled:\n  " + "\n  ".join(bad))
    return emit(decls, checker, path, entry)


def emit(decls, checker, path, entry):
    """The C, with no question asked about proof. Only `compile_c` and the
       fuzzer, which has another way to know, may call this."""
    em = Emitter(decls, checker, path)
    main_c = em.main(entry)
    return "\n".join(["// Generated by hewc from "
                      + os.path.basename(path) + ". Do not edit.",
                      RUNTIME, "\n".join(em.struct_c), "",
                      "\n\n".join(em.fn_c), "", main_c, ""])


def build(path, entry, out, flags=()):
    src = compile_c(path, entry)
    if out.endswith(".c"):
        with open(out, "w") as f:
            f.write(src)
        return
    r = subprocess.run(CC + list(flags) + ["-x", "c", "-", "-o", out],
                       input=src, text=True, capture_output=True)
    if r.returncode:
        raise Refused(f"the C compiler rejected the output, which is a bug "
                      f"in hewc:\n{r.stderr}")


def main(argv):
    if len(argv) != 4:
        print(__doc__)
        return 2
    try:
        build(*argv[1:4])
    except (Refused, ModuleError) as e:
        print(f"error: {e}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
