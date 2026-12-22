#!/usr/bin/env python3
"""
Receiver-aware call graph for uni-identity, restricted to hand-written code.

Functions are keyed pkg/Recv.Name so that `groups.Client.Create` and
`projects.Client.Create` stay distinct — the flaw that made the name-based
pass useless.

Call resolution:
  rbac.AllowRole(...)        -> package-qualified, exact
  common.Foo(...)            -> package-qualified, exact
  c.foo(...)  where c is the enclosing method's receiver -> same type
  foo(...)                   -> same package, free function
Anything else is dropped rather than guessed.

Excluded: pkg/openapi (generated transport), test/, *_test.go.

Question: which routes reach rbac.AllowRole, and is each one behind an
organization-scope check, as allowGrantProjectScope's doc comment claims?
"""
import re, os, sys
from collections import defaultdict, deque

ROOT = sys.argv[1]
SKIP_DIRS = ("/pkg/openapi", "/test/", "/generated", "/vendor")

FUNC = re.compile(
    r'^func\s+(?:\(\s*(\w+)\s+\*?([\w\[\]]+)\s*\)\s*)?([A-Za-z_]\w*)\s*[\(\[]')
QUALCALL = re.compile(r'\b([a-z][\w]*)\.([A-Z]\w*)\s*\(')
RECVCALL = re.compile(r'\b(\w+)\.([a-z]\w*)\s*\(')
BARECALL = re.compile(r'(?<![\w.])([a-z]\w*)\s*\(')

GUARD_ORG = ("AllowOrganizationScope", "AllowGlobalScope")
GUARD_PROJ = ("AllowProjectScope",)

fns = {}            # key -> dict(pkg, recv, name, file, line, body)


def pkg_of(path):
    return os.path.basename(os.path.dirname(path))


def collect():
    for dirpath, _, names in os.walk(ROOT):
        if any(s in dirpath + "/" for s in SKIP_DIRS):
            continue
        for n in sorted(names):
            if not n.endswith(".go") or n.endswith("_test.go"):
                continue
            p = os.path.join(dirpath, n)
            src = open(p, encoding="utf-8", errors="replace").read().split("\n")
            i = 0
            while i < len(src):
                m = FUNC.match(src[i])
                if not m:
                    i += 1
                    continue
                recvvar, recvtype, name = m.groups()
                depth = src[i].count("{") - src[i].count("}")
                j, buf = i, [src[i]]
                while depth <= 0 and j + 1 < len(src):
                    j += 1
                    buf.append(src[j])
                    depth += src[j].count("{") - src[j].count("}")
                while depth > 0 and j + 1 < len(src):
                    j += 1
                    buf.append(src[j])
                    depth += src[j].count("{") - src[j].count("}")
                pkg = pkg_of(p)
                key = f"{pkg}/{recvtype + '.' if recvtype else ''}{name}"
                fns[key] = dict(pkg=pkg, recv=recvtype, recvvar=recvvar,
                                name=name, file=p, line=i + 1,
                                body="\n".join(buf))
                i = j + 1


def resolve(key, f):
    """Edges out of f, as keys into fns."""
    out = set()
    body = f["body"]
    pkg, recv, recvvar = f["pkg"], f["recv"], f["recvvar"]

    for m in QUALCALL.finditer(body):          # pkgname.Exported(
        p, n = m.group(1), m.group(2)
        if p == recvvar:
            continue
        for cand in (f"{p}/{n}",):
            if cand in fns:
                out.add(cand)
        for k in fns:
            if k.startswith(f"{p}/") and k.endswith(f".{n}"):
                out.add(k)

    if recvvar:
        for m in RECVCALL.finditer(body):      # c.unexported(
            v, n = m.group(1), m.group(2)
            if v != recvvar:
                continue
            cand = f"{pkg}/{recv}.{n}"
            if cand in fns:
                out.add(cand)

    for m in BARECALL.finditer(body):          # free function, same package
        n = m.group(1)
        cand = f"{pkg}/{n}"
        if cand in fns and cand != key:
            out.add(cand)

    return out


def main():
    collect()
    fwd = {k: resolve(k, v) for k, v in fns.items()}
    rev = defaultdict(set)
    for a, bs in fwd.items():
        for b in bs:
            rev[b].add(a)

    target = "rbac/AllowRole"
    assert target in fns, "AllowRole not found"

    # backwards reachability, recording one shortest path per node
    parent = {target: None}
    q = deque([target])
    while q:
        n = q.popleft()
        for c in rev.get(n, ()):
            if c not in parent:
                parent[c] = n
                q.append(c)

    reach = set(parent) - {target}
    print(f"hand-written functions reaching rbac.AllowRole: {len(reach)}")
    print(f"(total hand-written functions analysed: {len(fns)})\n")

    def guard(k):
        b = fns[k]["body"]
        if any(g in b for g in GUARD_ORG):
            return "org/global"
        if any(g in b for g in GUARD_PROJ):
            return "PROJECT-SCOPE ONLY"
        return None

    # roots = reaching functions nobody else in the reaching set calls
    roots = [k for k in reach if not (rev.get(k, set()) & (reach | {target}))]

    print("=== entry routes (nothing in the reaching set calls them) ===")
    for k in sorted(roots):
        f = fns[k]
        # walk the path to AllowRole, looking for a guard anywhere on it
        path, cur, g = [], k, None
        while cur is not None:
            path.append(cur)
            if g is None:
                g = guard(cur)
            cur = parent[cur]
        rel = f["file"].replace(ROOT + "/", "")
        status = g or "!! NO SCOPE CHECK ON PATH"
        print(f"\n  {k}")
        print(f"      {rel}:{f['line']}")
        print(f"      guard: {status}")
        print(f"      path:  {' -> '.join(path)}")


main()
