"""hew — modules, content addressing, and the variance law.

A language without a way to collaborate is a toy, and a language that
lets a collaborator break you silently is worse than a toy. This is the
mechanism.

**The lockfile records the promise, not just a hash.** A hash tells you
something changed; the recorded signature tells you whether the change
was *allowed*. So `hew.lock` holds each declaration's canonical
signature text alongside its digest, and the variance checker reads the
promise and decides. It is also auditable: a human can read the lock and
see what was committed to, which a tree of hashes does not give you.

**The variance law**, from `docs/DESIGN.md` §12 — a revised signature may
only permit a subset of what the previous one permitted:

| clause | may only | checked by |
|---|---|---|
| `requires` | weaken | the solver: old ⇒ new |
| `ensures` | strengthen | the solver: new ⇒ old |
| `uses` | shrink | set containment |
| `fails` | shrink | set containment |
| parameter and return types | stay | equality |
| category | move toward `fact` | never back |
| a body | appear, never vanish | the trusted set only shrinks |
| `linear` | be dropped, never added | callers do not consume what was plain |
| a measure | change only inside a singleton SCC | rig 11 |

Preconditions and postconditions are the two that need a solver, which
is why this comes after verification conditions and not before. They
were the whole reason the law could not be enforced.
"""
from __future__ import annotations
import hashlib
import json
import os

from hewast import (parse, UseDecl, FnDecl, TypeDecl, EffectDecl,
                    ParseError, LexError)

LOCK = "hew.lock"
STD = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "std")


def standard(fn):
    """`io.read` for a body-less function the standard library declares,
       else None. By the file it came from, not its name: a program cannot
       obtain a trusted implementation by declaring one that looks right."""
    f = getattr(fn.line, "file", None)
    if fn.body is not None or not f \
            or os.path.dirname(os.path.abspath(f)) != STD:
        return None
    return os.path.splitext(os.path.basename(f))[0] + "." \
        + fn.name.split("$")[-1]


# ── canonical forms ─────────────────────────────────────────────────────

def canon_expr(n):
    """A deterministic rendering, so the digest depends on the claim and
       not on whitespace or comments."""
    from hewrun import show
    return show(n)


def canon_fn(fn: FnDecl) -> str:
    bits = [f"{fn.kind} {fn.name}("
            + ", ".join(f"{p.name}: {ty_s(p.ty)}" for p in fn.params)
            + f") -> {ty_s(fn.ret) if fn.ret else '?'}"]
    for r in fn.requires:
        bits.append(f"  requires {canon_expr(r)}")
    for e in fn.ensures:
        bits.append(f"  ensures {canon_expr(e)}")
    if fn.decreases is not None:
        bits.append(f"  decreases {canon_expr(fn.decreases)}")
    if fn.uses:
        bits.append("  uses { " + ", ".join(sorted(fn.uses)) + " }")
    if fn.fails:
        bits.append("  fails { " + ", ".join(
            f"{v.name}" + (" when " + canon_expr(v.when) if v.when else "")
            for v in sorted(fn.fails, key=lambda v: v.name)) + " }")
    bits.append(f"  body {'yes' if fn.body is not None else 'HOST'}")
    return "\n".join(bits)


def canon_type(t: TypeDecl) -> str:
    head = ("linear " if t.linear else "") + f"type {t.name} = "
    if t.kind == "record":
        head += "{ " + ", ".join(f"{f.name}: {ty_s(f.ty)}" for f in t.fields) + " }"
    elif t.kind == "sum":
        head += " | ".join(
            vn + ("(" + ", ".join(ty_s(p.ty) for p in pay) + ")" if pay else "")
            for vn, pay in t.variants)
    else:
        head += ty_s(t.base) if t.base else "?"
    if t.discharge:
        head += f" discharged_by {t.discharge}"
    out = [head]
    for w in t.where:
        out.append(f"  where {canon_expr(w)}")
    return "\n".join(out)


def canon_effect(e: EffectDecl) -> str:
    out = [f"effect {e.name}"]
    for op in e.ops:
        line = (f"  {op.name}("
                + ", ".join(f"{p.name}: {ty_s(p.ty)}" for p in op.params)
                + ")" + (f" -> {ty_s(op.ret)}" if op.ret else ""))
        for r in op.requires:
            line += f" requires {canon_expr(r)}"
        out.append(line)
    return "\n".join(out)


def ty_s(t):
    if t is None:
        return "?"
    return t.name + ("<" + ", ".join(ty_s(a) for a in t.args) + ">"
                     if t.args else "")


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:24]


# ── modules ─────────────────────────────────────────────────────────────

class ModuleError(Exception):
    pass


def read_module(path):
    try:
        return parse(open(path, encoding="utf-8").read(), path)
    except (ParseError, LexError) as e:
        raise ModuleError(str(e))


def collect(path, root=None, mods=None, order=None):
    """Read a module and everything it uses, keeping them separate."""
    root = os.path.dirname(path) if root is None else root
    mods = mods if mods is not None else {}
    order = order if order is not None else []
    key = os.path.splitext(os.path.basename(path))[0]
    if key in mods:
        return mods, order, key
    decls = read_module(path)
    mods[key] = decls
    order.append(key)
    for d in decls:
        if isinstance(d, UseDecl):
            dep = os.path.join(root, d.module + ".hew")
            if not os.path.exists(dep):
                dep = os.path.join(STD, d.module + ".hew")
            if not os.path.exists(dep):
                raise ModuleError(f"{path}:{d.line}: no module "
                                  f"{d.module!r} (looked for {dep})")
            collect(dep, root, mods, order)
    return mods, order, key


def declared(decls):
    return {d.name: d for d in decls if hasattr(d, "name")
            and not isinstance(d, UseDecl)}


def constructors(d):
    """What a sum type can be built from."""
    return [vn for vn, _ in d.variants] if isinstance(d, TypeDecl) else []


def load(path):
    """Resolve a module and its dependencies into one checkable program.

    A name is a LOCAL VIEW. Each module resolves its own names through
    its own map — its declarations plus what it imported, under whatever
    local names it chose. A canonical name is the bare name when only one
    module declares it, and `module$name` when two do, so clashing
    dependencies are both usable and the common case stays readable.

    A constructor comes with its type: whoever imports `Kind` may write
    `Art`, and two modules may each have an `Other`. One that was not
    imported and is not the only one of its name belongs to nobody, and is
    given a name nothing declares.

    The root module keeps its names as written, because its errors are
    the ones a person reads."""
    mods, order, rootkey = collect(path)

    # which bare names more than one module declares, a constructor being
    # one of them: `Short(x)` may build a sum or a refined integer
    owners, makers = {}, {}
    for m in order:
        for d in mods[m]:
            for vn in constructors(d):
                makers.setdefault(vn, set()).add(m)
        for n in {*declared(mods[m]),
                  *(vn for vn in makers if m in makers[vn])}:
            owners.setdefault(n, []).append(m)
    canon = {}
    for m in order:
        for n in declared(mods[m]):
            canon[(m, n)] = n if (len(owners[n]) == 1 or m == rootkey) \
                else f"{m}${n}"
    # a root name still wins over a dependency's, so a dependency that
    # clashes with the root gets prefixed
    for n, ms in owners.items():
        if rootkey in ms and len(ms) > 1:
            for m in ms:
                if m != rootkey and (m, n) in canon:
                    canon[(m, n)] = f"{m}${n}"
    clash = {vn for vn in makers if len(owners[vn]) > 1}

    def built(m, vn):
        return vn if vn not in clash or m == rootkey else f"{m}${vn}"

    out = []
    for m in order:
        view = {n: canon[(m, n)] for n in declared(mods[m])}
        cons = {vn: built(m, vn) for d in mods[m] for vn in constructors(d)}
        for d in mods[m]:
            if not isinstance(d, UseDecl):
                continue
            src = declared(mods.get(d.module, []))
            for orig, local in d.names:
                if orig not in src:
                    raise ModuleError(
                        f"module {m}: {d.module} declares no {orig!r}")
                if local in view and view[local] != canon[(d.module, orig)]:
                    raise ModuleError(
                        f"module {m}: {local!r} is already bound here. "
                        f"Rename the import: `use {d.module} {{ {orig} as "
                        f"<other> }}` — the importer resolves a collision, "
                        f"not the dependency")
                view[local] = canon[(d.module, orig)]
                for vn in constructors(src[orig]):
                    if cons.setdefault(vn, built(d.module, vn)) \
                            != built(d.module, vn):
                        raise ModuleError(
                            f"module {m}: {vn!r} is a constructor of two "
                            f"types it can see, one of them {d.module}'s "
                            f"{orig!r}")
        for vn in clash - set(view):
            cons.setdefault(vn, f"{m}${vn}")
        away = {n: " and ".join(ms) for n, ms in owners.items()
                if m not in ms and n not in view and n not in makers}
        for d in mods[m]:
            if not isinstance(d, UseDecl):
                out.append(rename(d, view, cons, m, away))
    return out


def program(path):
    """A file and everything it uses, checked. The one way in: every tool
       that takes a FILE takes it through here, so none can see less of a
       program than another. Raises ModuleError."""
    from hewrun import Checker
    decls = load(path)
    c = Checker(decls, path)
    c.check()
    return decls, c


RENAMEABLE = ("Name", "Call", "RecordLit", "TypeRef", "TypeDecl", "FnDecl",
              "Match")


def bound(node):
    """Every name a declaration binds: parameters, fields, `let`s,
       quantifier variables, and what an arm unpacks."""
    from hewast import Field, Let, Quant
    out = set()

    def go(n):
        if isinstance(n, (list, tuple)):
            for x in n:
                go(x)
        elif hasattr(n, "__dataclass_fields__"):
            if isinstance(n, (Field, Let)):
                out.add(n.name)
            elif isinstance(n, Quant):
                out.add(n.var)
            for k, v in vars(n).items():
                if k in ("arms", "handler"):
                    for _, binds, _ in v or []:
                        out.update(b[1] if isinstance(b, tuple) else b
                                   for b in binds or [])
                go(v)
    go(node)
    return out


def rename(node, view, cons=None, module=None, away=None):
    """Rewrite one module's declarations into canonical names.

    Error-variant names are NOT renamed: a variant is identified by name
    within a row, so the row vocabulary is shared across modules by
    design. Types, functions and sum-type constructors are.

    What another module declares and this one did not import is refused:
    left as written it would be whichever declaration kept its bare name,
    and that depends on what else is in the program.

    A `Name` that is a value and is bound in the declaration is that
    binding, whatever else has the name: no function is a value (law 14).
    A callee is the opposite, never a local."""
    import copy
    from hewast import (Name, Call, RecordLit, TypeRef, TypeDecl, FnDecl,
                        Match, FieldGet)
    node = copy.deepcopy(node)
    local = bound(node)
    cons, away = cons or {}, away or {}
    value = {**view, **cons}
    # An arm names a constructor and a signature a type. Only an expression
    # could mean either.
    either = {vn for vn in cons if view.get(vn, cons[vn]) != cons[vn]}

    def valued(n):
        if n.id in either:
            raise ModuleError(
                f"{node.name}: {n.id!r} is both a constructor and a "
                f"declaration it can see")
        return value[n.id] if n.id in value else here(n.id, n)

    def here(name, n):
        if name in away:
            raise ModuleError(
                f"module {module}: {node.name} (line "
                f"{getattr(n, 'line', None) or node.line}) says {name!r}, "
                f"declared by {away[name]} and not imported")
        return name

    def callee(n):
        while isinstance(n, FieldGet):
            n = n.obj
        return n if isinstance(n, Name) else None

    def go(n):
        if n is None or isinstance(n, (str, int, bool)):
            return
        if isinstance(n, TypeRef):
            base, pre = n.name, ""
            for p in ("&mut ", "&"):
                if base.startswith(p):
                    pre, base = p, base[len(p):]
                    break
            n.name = pre + (view[base] if base in view else here(base, n))
            for a in n.args:
                go(a)
            return
        if isinstance(n, Name):
            if n.id not in local:
                n.id = valued(n)
            return
        if isinstance(n, Call):
            f = callee(n.fn)
            if f is not None:
                f.id = valued(f)
                for a in n.args:
                    go(a)
                return
        if isinstance(n, RecordLit) and isinstance(n.ty, str):
            n.ty = view[n.ty] if n.ty in view else here(n.ty, n)
        if isinstance(n, Match):
            n.arms = [(cons.get(vn, vn), b, body) for vn, b, body in n.arms]
        for k, v in list(vars(n).items()):
            if k in ("name", "id", "ty", "module", "kind"):
                if k == "ty" and isinstance(v, TypeRef):
                    go(v)
                continue
            inside(v)

    def inside(v):
        """Whatever a field holds, however it is nested: a constructor's
           payload is a list in a pair in a list."""
        if isinstance(v, (list, tuple)):
            for x in v:
                inside(x)
        elif hasattr(v, "__dataclass_fields__"):
            go(v)

    if isinstance(node, (TypeDecl, FnDecl)):
        if node.name in view:
            node.name = view[node.name]
        if isinstance(node, TypeDecl):
            node.variants = [(cons.get(vn, vn), pay)
                             for vn, pay in node.variants]
            if node.discharge in view:
                node.discharge = view[node.discharge]
    go(node)
    return node


# ── the lockfile ────────────────────────────────────────────────────────

def snapshot(decls, sccs=None):
    """What a release commits to."""
    out = {}
    for d in decls:
        if isinstance(d, FnDecl):
            text = canon_fn(d)
        elif isinstance(d, TypeDecl):
            text = canon_type(d)
        elif isinstance(d, EffectDecl):
            text = canon_effect(d)
        else:
            continue
        entry = {"signature": text, "digest": digest(text)}
        if sccs and d.name in sccs:
            comp = sorted(sccs[d.name])
            # rig 11: a measure is private only in a singleton component,
            # so the component is what the lock has to remember.
            entry["scc"] = comp if len(comp) > 1 else []
        out[d.name] = entry
    return out


def imports_of(path):
    """What each module actually depends on, by name. With a wildcard
       import this would be unknowable, and the blast radius of a
       revision would be every module that said `use`."""
    mods, order, _ = collect(path)
    out = {}
    for m in order:
        for d in mods[m]:
            if isinstance(d, UseDecl):
                out.setdefault(m, {}).setdefault(d.module, [])
                out[m][d.module] += [o for o, _ in d.names]
    return {k: {m: sorted(set(v)) for m, v in sorted(dep.items())}
            for k, dep in sorted(out.items())}


def write_lock(path, decls, sccs=None, source=None):
    data = {"version": 1, "declarations": snapshot(decls, sccs)}
    if source:
        data["imports"] = imports_of(source)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")
    return data


def read_lock(path):
    if not os.path.exists(path):
        return None
    with open(path, encoding="utf-8") as f:
        return json.load(f)


# ── the variance law ────────────────────────────────────────────────────

def parse_sig(text):
    """Read a promise back out of the lockfile. The lock stores the
       canonical signature precisely so this is possible without the old
       source tree."""
    head, *rest = text.split("\n")
    out = {"head": head.strip(), "requires": [], "ensures": [],
           "decreases": None, "uses": set(), "fails": set(), "body": None,
           "where": []}
    for line in rest:
        line = line.strip()
        for k in ("requires", "ensures", "where"):
            if line.startswith(k + " "):
                out[k].append(line[len(k) + 1:])
        if line.startswith("decreases "):
            out["decreases"] = line[10:]
        if line.startswith("uses {"):
            out["uses"] = {x.strip() for x in line[6:-1].split(",") if x.strip()}
        if line.startswith("fails {"):
            out["fails"] = {x.strip().split(" when ")[0]
                            for x in line[7:-1].split(",") if x.strip()}
        if line.startswith("body "):
            out["body"] = line[5:]
    return out


def implies(checker, fn, hyp_src, goal_src):
    """Does `hyp` imply `goal`, for every value of this function's
       parameters? The solver answers; without it the law could only ever
       be string equality, which is why this came after §12a."""
    try:
        import z3                                   # noqa: F401
        import hewvc
    except ImportError:
        return "UNMODELLED", "no solver"
    try:
        return hewvc.implies(checker, fn, [reparse(t) for t in hyp_src],
                             [reparse(t) for t in goal_src])
    except Exception as e:                       # the solver must not
        return "UNMODELLED", f"{type(e).__name__}: {e}"   # mask a change


def reparse(text):
    """A canonical predicate back into an AST."""
    decls = parse(f"fn _v() -> bool requires {text} {{ true }}", "<lock>")
    return decls[0].requires[0]


def variance(checker, decls, lock):
    """Every way a revision can break someone who depended on it."""
    out = []                      # (severity, name, message)
    old = lock.get("declarations", {})
    now = {d.name: d for d in decls if hasattr(d, "name")}
    sccs = checker.sccs()

    for name, rec in sorted(old.items()):
        d = now.get(name)
        if d is None:
            out.append(("BREAKING", name,
                        "removed. Everything that used it is broken; a "
                        "removal is a new name, not a revision"))
            continue
        text = (canon_fn(d) if isinstance(d, FnDecl) else
                canon_type(d) if isinstance(d, TypeDecl) else
                canon_effect(d) if isinstance(d, EffectDecl) else None)
        if text is None or digest(text) == rec["digest"]:
            continue

        o = parse_sig(rec["signature"])
        n = parse_sig(text)

        if o["head"] != n["head"]:
            oc = o["head"].split()[0]
            nc = n["head"].split()[0]
            if (oc, nc) == ("fn", "fact"):
                out.append(("ok", name,
                            "fn became fact: more permissive, which is the "
                            "one direction category variance allows"))
            elif (oc, nc) == ("fact", "fn"):
                out.append(("BREAKING", name,
                            "fact became fn. A specification may call a "
                            "fact and never a fn, so every caller in "
                            "specification position is broken"))
            else:
                out.append(("BREAKING", name,
                            f"signature changed:\n      was  {o['head']}"
                            f"\n      now  {n['head']}"))

        if isinstance(d, FnDecl):
            # requires may only WEAKEN: a caller proved the old one
            if o["requires"] != n["requires"]:
                k, why = implies(checker, d, o["requires"], n["requires"])
                out.append((
                    "ok" if k == "PROVED" else "BREAKING", name,
                    "precondition weakened, so every existing call site "
                    "still satisfies it" if k == "PROVED" else
                    f"precondition STRENGTHENED ({k}): a caller that "
                    f"satisfied\n        {' && '.join(o['requires']) or 'true'}"
                    f"\n      may not satisfy\n        "
                    f"{' && '.join(n['requires'])}"
                    + (f"\n      {why}" if why else "")))
            # ensures may only STRENGTHEN: a caller assumed the old one
            if o["ensures"] != n["ensures"]:
                k, why = implies(checker, d, n["ensures"], o["ensures"])
                out.append((
                    "ok" if k == "PROVED" else "BREAKING", name,
                    "postcondition strengthened, so every caller that "
                    "relied on the old one still may" if k == "PROVED" else
                    f"postcondition WEAKENED ({k}): a caller relied on"
                    f"\n        {' && '.join(o['ensures'])}"
                    f"\n      which the new one no longer gives"
                    + (f"\n      {why}" if why else "")))
            for clause in ("uses", "fails"):
                grew = n[clause] - o[clause]
                if grew:
                    out.append(("BREAKING", name,
                                f"`{clause}` row grew by {sorted(grew)}. A "
                                f"row may only shrink: a caller's own row "
                                f"does not contain what was not there"))
                elif o[clause] - n[clause]:
                    out.append(("ok", name,
                                f"`{clause}` row shrank by "
                                f"{sorted(o[clause] - n[clause])}"))
            if o["body"] == "yes" and n["body"] == "HOST":
                out.append(("BREAKING", name,
                            "lost its body and became host-provided. The "
                            "trusted set may only shrink; this grows it"))
            elif o["body"] == "HOST" and n["body"] == "yes":
                out.append(("ok", name,
                            "gained a body: the trusted set shrank"))
            if o["decreases"] != n["decreases"]:
                comp = sorted(sccs.get(name, frozenset([name])))
                if len(comp) > 1:
                    out.append(("BREAKING", name,
                                f"measure changed inside a multi-member "
                                f"component {comp}. Rig 11: a measure is "
                                f"private only in a singleton, so the whole "
                                f"component must be re-verified together"))
                else:
                    out.append(("ok", name,
                                "measure changed in a singleton component, "
                                "where it is private (rig 11)"))

        if isinstance(d, TypeDecl):
            was_linear = rec["signature"].startswith("linear ")
            if not was_linear and d.linear:
                out.append(("BREAKING", name,
                            "became `linear`. Existing callers do not "
                            "consume it, so every one of them now leaks"))
            elif was_linear and not d.linear:
                out.append(("ok", name,
                            "stopped being `linear`: a caller that consumed "
                            "it is still correct"))
            if o["where"] != n["where"]:
                out.append(("BREAKING", name,
                            "refinement changed. Strengthening breaks every "
                            "constructor, weakening breaks every consumer; "
                            "either way the whole program needs re-checking"))

    for name in sorted(set(now) - set(old)):
        if hasattr(now[name], "name"):
            out.append(("ok", name, "new"))
    return out
