"""hew — lexer and parser.

Subset for the first cut: types with refinements, functions with the six
signature clauses, effects, expressions, match, quantifiers, raise/else.
No solver, no borrow checker. Refinements are checked dynamically.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any, Optional
import re

import hewfloat

# ───────────────────────────────────────────────────────────────── lexer

KEYWORDS = {
    "linear", "discharged_by", "mut", "fn", "fact", "type", "effect", "let",
    "match", "if", "else", "while", "raise",
    "requires", "ensures", "uses", "fails", "budget", "lemmas", "where",
    "when", "all", "any", "one", "the", "count", "in", "true", "false",
    "return", "invariant", "decreases", "assume", "because", "refutes", "with",
    "within", "together",
}

# Those an expression or a statement may start or go on with, so that a
# variable called one could be made and never read.
TAKEN = {
    "all", "any", "one", "the", "count", "true", "false", "let", "if",
    "else", "while", "match", "raise", "return",
}

TOKEN = re.compile(r"""
    (?P<ws>\s+)
  | (?P<comment>//[^\n]*)
  | (?P<flt>\d[\d_]*\.\d[\d_]*(?:[eE][-+]?\d+)?f?(?![A-Za-z_0-9]))
  | (?P<badflt>\d[\d_]*\.\d[A-Za-z_0-9]*)
  | (?P<num>\d[\d_]*)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<name>[A-Za-z_][A-Za-z_0-9]*)
  | (?P<op>==>|==|!=|<=|>=|&&|\|\||->|=>|\.\.|::|[-+*/%<>=!&|^~?.,:;(){}\[\]@])
""", re.X)


@dataclass
class Tok:
    kind: str
    text: str
    line: int
    col: int

    def __repr__(self):
        return f"{self.kind}:{self.text!r}@{self.line}"


class Line(int):
    """A line number that knows its file. A program is several files, so a
       position without one names the wrong place as soon as it is merged."""
    file = None

    @classmethod
    def of(cls, n, file):
        out = cls(n)
        out.file = file
        return out


def at(file, line):
    """`file:line`, preferring the file the line itself came from."""
    return f"{getattr(line, 'file', None) or file}:{int(line or 0)}"


class LexError(Exception):
    pass


def lex(src: str) -> list[Tok]:
    toks, i, line, bol = [], 0, 1, 0
    while i < len(src):
        m = TOKEN.match(src, i)
        if not m:
            raise LexError(f"line {line}: unexpected {src[i]!r}")
        kind = m.lastgroup
        text = m.group()
        if kind == "ws":
            line += text.count("\n")
            if "\n" in text:
                bol = i + text.rindex("\n") + 1
        elif kind == "comment":
            pass
        else:
            if kind == "name" and text in KEYWORDS:
                kind = "kw"
            toks.append(Tok(kind, text, line, i - bol))
        i = m.end()
    toks.append(Tok("eof", "", line, 0))
    return toks


# ───────────────────────────────────────────────────────────────── AST

@dataclass
class UseDecl:
    """`use other { a, b as c }` — the importer names what it depends on.

    Explicit and renameable, for three reasons. A wildcard import makes
    ADDING a declaration a breaking change, which the variance law
    exists to forbid: if you imported everything and the dependency
    grows a name you already use, their addition breaks you. The
    importer, not the dependency, is the only party who can resolve a
    collision without forking. And the lockfile can then record exactly
    what you depend on, so the blast radius of a revision is computable
    rather than "everything that said `use`"."""
    module: str
    names: list                     # (exported name, local name)
    line: int


@dataclass
class TypeRef:
    name: str
    args: list["TypeRef"] = field(default_factory=list)
    line: int = 0


@dataclass
class Field:
    name: str
    ty: TypeRef


@dataclass
class TypeDecl:
    name: str
    kind: str                       # "record" | "sum" | "alias"
    fields: list[Field]
    variants: list[tuple[str, list[Field]]]
    base: Optional[TypeRef]
    where: list[Any]
    line: int
    linear: bool = False
    discharge: object = None


@dataclass
class FailVariant:
    name: str
    payload: list[Field]
    when: Any
    line: int


@dataclass
class EffectOp:
    name: str
    params: list[Field]
    ret: Optional[TypeRef]
    requires: list[Any]


@dataclass
class EffectDecl:
    name: str
    ops: list[EffectOp]
    line: int


@dataclass
class FnDecl:
    name: str
    params: list[Field]
    ret: Optional[TypeRef]
    requires: list[Any]
    ensures: list[Any]
    decreases: Optional[Any]
    uses: list[str]
    fails: list[FailVariant]
    budget: Optional[int]
    lemmas: list[str]
    body: Optional[Any]
    line: int
    kind: str = "fn"                # "fn" | "fact"

    @property
    def is_fact(self) -> bool:
        return self.kind == "fact"


# expressions
@dataclass
class Lit:
    value: Any
    line: int = 0


@dataclass
class Name:
    id: str
    line: int = 0


@dataclass
class Bin:
    op: str
    l: Any
    r: Any
    line: int = 0
    # Filled in by the type checker: the width this result must fit, and
    # whether it is signed. The interpreter used Python integers, which
    # never overflow, while the VC generator used bitvectors, which do —
    # so the two disagreed about what a program means.
    width: int = 0
    signed: bool = False


@dataclass
class Un:
    op: str
    e: Any
    line: int = 0


@dataclass
class Call:
    fn: Any
    args: list[Any]
    line: int = 0


@dataclass
class FieldGet:
    obj: Any
    name: str
    line: int = 0


@dataclass
class Index:
    obj: Any
    key: Any
    line: int = 0


@dataclass
class RecordLit:
    ty: str
    fields: list[tuple[str, Any]]
    line: int = 0


@dataclass
class Range:
    """`lo .. hi` — the integers from lo up to but not including hi.

    Only ever a quantifier source. It exists because `all c in xs` ranges
    over a collection's ELEMENTS, and the ordering property of any
    array-backed structure is a claim about POSITIONS. Without it an
    author has no way to say the true thing and says a weaker one."""
    lo: Any
    hi: Any
    line: int = 0


@dataclass
class Quant:
    kind: str                        # all | any | one | the | count
    var: str
    src: Any                         # expression (collection) or TypeRef
    over_type: bool
    pred: Any
    line: int = 0


@dataclass
class Let:
    name: str
    value: Any
    handler: Optional[list[tuple[str, Optional[str], Any]]]
    line: int = 0
    # `let xs: list<Cell> = ...` — an optional declared type. The error
    # for an empty list literal said "write the type at the binding"
    # and there was no way to write a type at a binding, so an empty
    # collection could not be bound at all.
    ty: Any = None


@dataclass
class Try:
    inner: Any
    line: int = 0


@dataclass
class Raise:
    variant: str
    payload: list[tuple[str, Any]]
    line: int = 0


@dataclass
class Match:
    scrut: Any
    arms: list[tuple[str, Optional[str], Any]]
    line: int = 0


@dataclass
class If:
    cond: Any
    then: Any
    els: Optional[Any]
    line: int = 0


@dataclass
class Block:
    stmts: list[Any]
    line: int = 0


@dataclass
class While:
    cond: Any
    invariants: list
    decreases: Optional[Any]
    body: Any
    line: int = 0


@dataclass
class Within:
    """A budget of your own. Go needs `WithTimeout` plus a remembered
    `defer cancel()`; the release here is structural, so there is no
    second thing to forget and no site that can skip it."""
    ms: Any
    body: Any
    els: Any
    line: int = 0


@dataclass
class Serve:
    """`serve port { f(it, x) } else { g(it) }`: a task for whoever connects,
    until the program is told to stop. `it` is who connected. The `else` is
    for one that there is no room for, and that nothing was done for."""
    port: Any
    body: Any
    els: Any
    line: int = 0


@dataclass
class Hold:
    """One line of a `hold`: a call whose answer is kept, by a task that
    nobody waits for, until the function that began it returns. The line is
    a `Let` of this. What it binds is a `held<T>`: whoever is given that may
    lend it to a function that takes a `&mut T`, and has it to themselves
    until the function returns."""
    call: Any
    line: int = 0


@dataclass
class Task:
    """One line of a `together`: a call that runs beside the others, and
    what stands for it if it runs out of memory. The line is a `Let` of
    this, and `names` is all that the same `together` binds. So a program
    reads as if they ran one after another, and gets the same answers."""
    call: Any
    els: Any
    names: tuple
    line: int = 0


@dataclass
class Assign:
    target: Any
    value: Any
    line: int = 0


@dataclass
class Return:
    e: Any
    line: int = 0


class ParseError(Exception):
    pass


BINPREC = [
    (["==>"], 1),
    (["||"], 2),
    (["&&"], 3),
    (["==", "!=", "<", ">", "<=", ">="], 4),
    (["in"], 4),
    (["|"], 5),
    (["^"], 6),
    (["&"], 7),
    (["+", "-"], 8),
    (["*", "/", "%"], 9),
]


class Parser:
    def __init__(self, toks: list[Tok], filename="<hew>"):
        self.t = toks
        self.i = 0
        self.file = filename
        self.no_record = 0    # record literals are ambiguous with a block opener

    # ── helpers
    def peek(self, k=0) -> Tok:
        return self.t[min(self.i + k, len(self.t) - 1)]

    def at(self, text) -> bool:
        return self.peek().text == text

    def at_kind(self, kind) -> bool:
        return self.peek().kind == kind

    def next(self) -> Tok:
        t = self.t[self.i]
        self.i += 1
        return t

    def expect(self, text) -> Tok:
        if not self.at(text):
            t = self.peek()
            raise ParseError(
                f"{self.file}:{t.line}: expected {text!r}, found {t.text!r}")
        return self.next()

    def name(self) -> Tok:
        """What something is being called."""
        t = self.peek()
        if t.text in TAKEN:
            raise ParseError(
                f"{self.file}:{t.line}: `{t.text}` is a word of the "
                f"language, so nothing can be called that")
        if t.kind not in ("name", "kw"):
            raise ParseError(
                f"{self.file}:{t.line}: expected a name, found {t.text!r}")
        return self.next()

    def accept(self, text) -> bool:
        if self.at(text):
            self.next()
            return True
        return False

    # ── top level
    def parse(self):
        decls = []
        while not self.at_kind("eof"):
            if self.at("type") or (self.at("linear") and self.peek(1).text == "type"):
                decls.append(self.type_decl())
            elif self.at("fn") or self.at("fact"):
                decls.append(self.fn_decl())
            elif self.at("effect"):
                decls.append(self.effect_decl())
            elif self.at("use"):
                line = self.next().line
                mod = self.next().text
                self.expect("{")
                names = []
                while not self.at("}"):
                    orig = self.next().text
                    local = orig
                    if self.accept("as"):
                        local = self.next().text
                    names.append((orig, local))
                    if not self.accept(","):
                        break
                self.expect("}")
                if not names:
                    raise ParseError(
                        f"{self.file}:{line}: `use {mod} {{ }}` imports "
                        f"nothing. Name what you depend on")
                decls.append(UseDecl(mod, names, line))
            else:
                t = self.peek()
                raise ParseError(
                    f"{self.file}:{t.line}: expected a declaration, found {t.text!r}")
        return decls

    def type_ref(self) -> TypeRef:
        if self.at("&"):
            self.next()
            mut = self.accept("mut")
            inner = self.type_ref()
            return TypeRef(("&mut " if mut else "&") + inner.name,
                           inner.args, inner.line)
        t = self.next()
        if t.kind not in ("name", "kw"):
            raise ParseError(f"{self.file}:{t.line}: expected a type, found {t.text!r}")
        args = []
        if self.at("<"):
            self.next()
            while not self.at(">"):
                args.append(self.type_ref())
                if not self.accept(","):
                    break
            self.expect(">")
        return TypeRef(t.text, args, t.line)

    def field_list(self, close: str, names=False) -> list[Field]:
        """`names` if they are variables: a field may be called `count`."""
        out = []
        while not self.at(close):
            n = (self.name() if names else self.next()).text
            self.expect(":")
            out.append(Field(n, self.type_ref()))
            if not self.accept(","):
                break
        self.expect(close)
        return out

    def type_decl(self) -> TypeDecl:
        line = self.peek().line
        linear = self.accept("linear")
        self.expect("type")
        name = self.next().text
        self.expect("=")
        fields, variants, base, kind = [], [], None, "alias"
        if self.at("{"):
            self.next()
            fields = self.field_list("}")
            kind = "record"
        elif self.at("|"):
            kind = "sum"
            while self.accept("|"):
                vn = self.next().text
                payload = []
                if self.accept("("):
                    idx = 0
                    while not self.at(")"):
                        payload.append(Field(f"_{idx}", self.type_ref()))
                        idx += 1
                        if not self.accept(","):
                            break
                    self.expect(")")
                variants.append((vn, payload))
        else:
            base = self.type_ref()
        discharge = None
        if self.accept("discharged_by"):
            discharge = self.next().text
        where = []
        if self.accept("where"):
            while True:
                where.append(self.expr())
                if not self.accept(","):
                    break
        return TypeDecl(name, kind, fields, variants, base, where, line,
                        linear, discharge)

    def effect_decl(self) -> EffectDecl:
        line = self.expect("effect").line
        name = self.next().text
        self.expect("{")
        ops = []
        while not self.at("}"):
            opname = self.next().text
            self.expect("(")
            params = self.field_list(")")
            ret = None
            if self.accept("->"):
                ret = self.type_ref()
            reqs = []
            while self.at("requires"):
                self.next()
                while True:
                    reqs.append(self.expr())
                    if not self.accept(","):
                        break
            ops.append(EffectOp(opname, params, ret, reqs))
            self.accept(",")
        self.expect("}")
        return EffectDecl(name, ops, line)

    # Why a `fact` carries exactly one clause: `requires` is what makes a
    # function partial, and nothing discharges a precondition at a use site
    # inside a specification. `uses`/`fails`/`budget` are the effect and
    # error machinery a fact is defined by not having. `ensures` survives
    # because it is checked, not assumed — it adds no way to be wrong.
    FACT_CLAUSE_WHY = {
        "requires": "a fact is total; a precondition would make it partial, "
                    "and nothing discharges one in specification position. "
                    "Make the fact total and say the condition in `ensures` "
                    "as an implication",
        "uses":     "a fact performs no effects; that is the point of it",
        "fails":    "a fact is total and cannot fail",
        "budget":   "a budget is a runtime resource bound; a fact has no run "
                    "time of its own",
        "lemmas":   "not yet checked for a fn either; not available on a fact",
        "decreases": "a fact terminates because the fact call graph is "
                     "acyclic, so there is no back-edge for a measure to "
                     "guard",
    }

    def fn_decl(self) -> FnDecl:
        kind = "fact" if self.at("fact") else "fn"
        line = self.next().line
        name = self.name().text
        self.expect("(")
        params = self.field_list(")", names=True)
        ret = None
        if self.accept("->"):
            ret = self.type_ref()

        requires, ensures, uses, fails, lemmas = [], [], [], [], []
        budget, decreases = None, None
        seen = []
        while self.peek().text in ("requires", "ensures", "decreases", "uses",
                                   "fails", "budget", "lemmas"):
            kw = self.next().text
            if kind == "fact" and kw != "ensures":
                raise ParseError(
                    f"{self.file}:{line}: `fact {name}` declares {kw!r}; a fact "
                    f"declares `ensures` and nothing else.\n"
                    f"        {self.FACT_CLAUSE_WHY[kw]}")
            seen.append(kw)
            if kw in ("requires", "ensures"):
                lst = requires if kw == "requires" else ensures
                while True:
                    lst.append(self.expr())
                    if not self.accept(","):
                        break
            elif kw == "decreases":
                decreases = self.expr()
            elif kw == "uses":
                self.expect("{")
                while not self.at("}"):
                    base = self.next().text
                    nm = base
                    while self.accept("."):
                        nm += "." + self.next().text
                    if self.accept("("):
                        depth = 1
                        while depth:
                            if self.at("("):
                                depth += 1
                            elif self.at(")"):
                                depth -= 1
                            self.next()
                    uses.append(nm)
                    if not self.accept(","):
                        break
                self.expect("}")
            elif kw == "fails":
                self.expect("{")
                while not self.at("}"):
                    vl = self.peek().line
                    vn = self.next().text
                    payload = []
                    if self.accept("{"):
                        payload = self.field_list("}")
                    cond = None
                    if self.accept("when"):
                        cond = self.expr()
                    fails.append(FailVariant(vn, payload, cond, vl))
                    if not self.accept(","):
                        break
                self.expect("}")
            elif kw == "budget":
                budget = int(self.next().text.replace("_", ""))
            elif kw == "lemmas":
                self.expect("{")
                while not self.at("}"):
                    lemmas.append(self.next().text)
                    if not self.accept(","):
                        break
                self.expect("}")

        self.clause_order_check(seen, line)

        body = None
        if self.at("{"):
            body = self.block()
        if kind == "fact" and body is None:
            raise ParseError(f"{self.file}:{line}: `fact {name}` has no body; "
                             f"a fact is a definition, not a declaration")
        return FnDecl(name, params, ret, requires, ensures, decreases, uses,
                      fails, budget, lemmas, body, line, kind)

    # `decreases` sits where it sits on a `while`: immediately after the
    # thing the body must preserve. A loop writes `invariant` then
    # `decreases`; a signature writes `ensures` then `decreases`. Same
    # obligation, same position, one form to remember.
    ORDER = ["requires", "ensures", "decreases", "uses", "fails",
             "budget", "lemmas"]

    def clause_order_check(self, seen, line):
        """Principle 4: one canonical form. Clauses come in a fixed order."""
        idx = [self.ORDER.index(k) for k in seen]
        if idx != sorted(idx):
            bad = next(a for a, b in zip(seen, sorted(seen, key=self.ORDER.index))
                       if a != b)
            raise ParseError(
                f"{self.file}:{line}: signature clauses out of order at {bad!r}; "
                f"expected {' '.join(self.ORDER)}")
        if len(set(seen)) != len(seen):
            raise ParseError(f"{self.file}:{line}: duplicate signature clause")

    # ── statements / expressions
    def block(self) -> Block:
        line = self.expect("{").line
        stmts = []
        while not self.at("}"):
            if self.at("together"):
                stmts += self.together()
            elif self.peek().text == "hold" and self.peek(1).text == "{":
                stmts += self.hold()
            elif self.peek().text == "serve" and (
                    self.peek(1).kind in ("name", "num")):
                stmts.append(self.serve())
            else:
                stmts.append(self.stmt())
            self.accept(";")
        self.expect("}")
        return Block(stmts, line)

    def serve(self):
        line = self.next().line
        self.no_record += 1
        port = self.expr()
        self.no_record -= 1
        body = self.block()
        self.expect("else")
        return Serve(port, body, self.block(), line)

    def hold(self):
        line, lets = self.next().line, []
        self.expect("{")
        while not self.at("}"):
            name = self.name()
            self.expect("=")
            lets.append(Let(name.text, Hold(self.expr(), name.line), None,
                            name.line))
            if not self.accept(","):
                break
        self.expect("}")
        if not lets:
            raise ParseError(f"{self.file}:{line}: a `hold` with nothing in it")
        return lets

    def together(self):
        line, lets = self.next().line, []
        self.expect("{")
        while not self.at("}"):
            name = self.name()
            self.expect("=")
            call = self.expr()
            els = self.block() if self.accept("else") else None
            lets.append(Let(name.text, Task(call, els, (), line), None,
                            name.line))
            if not self.accept(","):
                break
        self.expect("}")
        if not lets:
            raise ParseError(f"{self.file}:{line}: a `together` with nothing "
                             f"in it")
        names = tuple(s.name for s in lets)
        for s in lets:
            if names.count(s.name) > 1:
                raise ParseError(f"{self.file}:{s.line}: two tasks of one "
                                 f"`together` are both {s.name!r}")
            s.value.names = names
        return lets

    def stmt(self):
        if self.at("while"):
            return self.while_stmt()
        if self.at("let"):
            line = self.next().line
            name = self.name().text
            ty = None
            if self.accept(":"):
                ty = self.type_ref()
            self.expect("=")
            val = self.expr()
            handler = None
            if self.accept("else"):
                handler = self.arms()
            return Let(name, val, handler, line, ty)
        if self.at("return"):
            line = self.next().line
            return Return(self.expr(), line)
        if self.at("raise"):
            return self.raise_expr()
        e = self.expr()
        if self.at("="):
            line = self.next().line
            return Assign(e, self.expr(), line)
        if self.at("else"):
            line = self.next().line
            return Let("_", e, self.arms(), line)
        return e

    def while_stmt(self):
        line = self.expect("while").line
        self.no_record += 1
        cond = self.expr()
        self.no_record -= 1
        invs, dec = [], None
        while self.at("invariant") or self.at("decreases"):
            if self.accept("invariant"):
                while True:
                    invs.append(self.expr())
                    if not self.accept(","):
                        break
            else:
                self.expect("decreases")
                dec = self.expr()
        return While(cond, invs, dec, self.block(), line)

    def arms(self):
        self.expect("{")
        arms = []
        while not self.at("}"):
            vn = self.next().text
            binds = []
            if self.accept("{"):
                while not self.at("}"):
                    binds.append(self.next().text)
                    if not self.accept(","):
                        break
                self.expect("}")
            elif self.accept("("):
                idx = 0
                while not self.at(")"):
                    binds.append((f"_{idx}", self.name().text))
                    idx += 1
                    if not self.accept(","):
                        break
                self.expect(")")
            self.expect("=>")
            arms.append((vn, binds, self.expr()))
            self.accept(",")
        self.expect("}")
        return arms

    def raise_expr(self):
        line = self.expect("raise").line
        vn = self.next().text
        payload = []
        if self.accept("{"):
            while not self.at("}"):
                fn = self.next().text
                self.expect(":")
                payload.append((fn, self.expr()))
                if not self.accept(","):
                    break
            self.expect("}")
        return Raise(vn, payload, line)

    def expr(self):
        return self.binary(0)

    def binary(self, level):
        if level >= len(BINPREC):
            return self.unary()
        ops, _ = BINPREC[level]
        left = self.binary(level + 1)
        while self.peek().text in ops:
            op = self.next().text
            right = self.binary(level + 1)
            left = Bin(op, left, right, left.line if hasattr(left, "line") else 0)
        return left

    def unary(self):
        if self.at("!") or self.at("-"):
            t = self.next()
            return Un(t.text, self.unary(), t.line)
        return self.postfix()

    def postfix(self):
        e = self.primary()
        while True:
            if self.at("."):
                self.next()
                f = self.next()
                if f.kind in ("num", "flt"):
                    raise ParseError(f"{self.file}:{f.line}: {f.text!r} is not "
                                     f"a field name")
                e = FieldGet(e, f.text, e.line)
            elif self.at("("):
                self.next()
                saved, self.no_record = self.no_record, 0
                args = []
                while not self.at(")"):
                    args.append(self.expr())
                    if not self.accept(","):
                        break
                self.no_record = saved
                self.expect(")")
                e = Call(e, args, e.line)
            elif self.at("["):
                self.next()
                k = self.expr()
                self.expect("]")
                e = Index(e, k, e.line)
            elif self.at("?"):
                t = self.next()
                raise ParseError(
                    f"{self.file}:{t.line}: `?` was deleted. Every call is "
                    f"checked against the caller's `fails` row, marked or "
                    f"not, so `?` said nothing the call did not already say")
            else:
                return e

    def primary(self):
        t = self.peek()
        if t.text in ("all", "any", "one", "the", "count"):
            self.next()
            var = self.name().text
            over_type = False
            if self.accept("in"):
                src = self.expr()
                if self.accept(".."):
                    src = Range(src, self.expr(), t.line)
            else:
                self.expect(":")
                src = self.type_ref()
                over_type = True
            self.expect("::")
            return Quant(t.text, var, src, over_type, self.expr(), t.line)
        if t.text == "match":
            self.next()
            self.no_record += 1
            scrut = self.expr()
            self.no_record -= 1
            return Match(scrut, self.arms(), t.line)
        if t.text == "if":
            self.next()
            self.no_record += 1
            cond = self.expr()
            self.no_record -= 1
            then = self.block()
            els = None
            if self.accept("else"):
                els = self.block() if self.at("{") else self.expr()
            return If(cond, then, els, t.line)
        if t.text == "within":
            self.next()
            self.no_record += 1
            ms = self.expr()
            self.no_record -= 1
            body = self.block()
            self.expect("else")
            return Within(ms, body, self.block(), t.line)
        if t.text == "raise":
            return self.raise_expr()
        if t.kind == "flt":
            self.next()
            v = hewfloat.literal(t.text)
            if v is None:
                raise ParseError(f"{self.file}:{t.line}: {t.text} is past "
                                 f"the largest an "
                                 f"{'f32' if t.text[-1] == 'f' else 'f64'} "
                                 f"has")
            return Lit(v, t.line)
        if t.kind == "badflt":
            raise ParseError(
                f"{self.file}:{t.line}: {t.text} is not a number. An f32 is "
                f"written `0.5f` or `1.0e-6f`, and an f64 the same with no "
                f"`f`")
        if t.kind == "num":
            self.next()
            return Lit(int(t.text.replace("_", "")), t.line)
        if t.kind == "str":
            self.next()
            return Lit(t.text[1:-1], t.line)
        if t.text in ("true", "false"):
            self.next()
            return Lit(t.text == "true", t.line)
        if self.at("("):
            self.next()
            saved, self.no_record = self.no_record, 0
            e = self.expr()
            self.no_record = saved
            self.expect(")")
            return e
        if self.at("{"):
            return self.block()
        if self.at("["):
            self.next()
            items = []
            while not self.at("]"):
                items.append(self.expr())
                if not self.accept(","):
                    break
            self.expect("]")
            return Call(Name("__list", t.line), items, t.line)
        if t.kind in ("name", "kw"):
            self.next()
            # record literal: Name { f: e, ... }
            if self.at("{") and t.text[0].isupper() and not self.no_record:
                self.next()
                fs = []
                while not self.at("}"):
                    fn = self.next().text
                    self.expect(":")
                    fs.append((fn, self.expr()))
                    if not self.accept(","):
                        break
                self.expect("}")
                return RecordLit(t.text, fs, t.line)
            return Name(t.text, t.line)
        raise ParseError(f"{self.file}:{t.line}: unexpected {t.text!r}")


def parse(src: str, filename="<hew>"):
    toks = lex(src)
    for t in toks:
        t.line = Line.of(t.line, filename)
    return Parser(toks, filename).parse()
