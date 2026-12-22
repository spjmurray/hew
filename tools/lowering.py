#!/usr/bin/env python3
"""Can the effect row drive coroutine lowering?

DESIGN section 11 claims it can, and says plainly that if it cannot, the
execution model is back to Go's growable stacks. That claim is the
keystone of the whole runtime design and it had never been tested. It is
testable without a compiler: the claim is about whether the row
partitions the call graph, and the row machinery is real.

Five hypotheses, each answered against running code:

  H1 SOUND      no function that can reach a suspend point lacks a
                suspending effect in its own row
  H2 TIGHT      every function the row colours can actually reach a
                suspend point (over-colouring is a cost, not a hole)
  H3 SIZED      every suspendable function's frame is statically sized,
                so suspended state is bounded
  H4 SYNTACTIC  the suspendable set is computable from function bodies
                alone, without the edges the runtime creates
  H5 COMPOSABLE the combinators that make colouring bearable elsewhere
                -- map, retry, with_timeout -- can be written

    python3 tools/lowering.py examples/chan.hew [more.hew ...]
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))

from hewast import parse, Call, Name, FieldGet, ParseError      # noqa: E402
from hewrun import Checker, walk                                # noqa: E402

SUSPENDING = {"chan.send", "chan.recv"}        # the operations that block


def analyse(path, suspending=SUSPENDING):
    src = open(path, encoding="utf-8").read()
    decls = parse(src, path)
    c = Checker(decls, path)
    errs = c.check()
    g = c.graph()
    comp = c.sccs()

    # ── the row's answer: coloured iff a suspending op is in the row
    coloured = {n for n, fn in c.fns.items()
                if set(fn.uses) & suspending}

    # ── the truth: can this function reach a suspend point at all?
    #    over the FULL graph, including the edges the runtime creates.
    performs = set()
    for r in c.regions():
        if r.owner not in c.fns:
            continue
        for n in walk(r.node):
            if isinstance(n, Call) and isinstance(n.fn, FieldGet) \
                    and isinstance(n.fn.obj, Name):
                if f"{n.fn.obj.id}.{n.fn.name}" in suspending:
                    performs.add(r.owner)
    reaches = set(performs)
    changed = True
    while changed:
        changed = False
        for n, outs in g.items():
            if n in reaches or n not in c.fns:
                continue
            if any(m in reaches for m in outs):
                reaches.add(n)
                changed = True

    # ── and the answer a body-only analysis would give: syntactic calls
    #    only, no construction edge and no discharge edge.
    syn = {n: set() for n in c.fns}
    for fn in c.fns.values():
        if fn.body is None:
            continue
        for n in walk(fn.body):
            if isinstance(n, Call) and isinstance(n.fn, Name) \
                    and n.fn.id in c.fns:
                syn[fn.name].add(n.fn.id)
    syn_reaches = set(performs)
    changed = True
    while changed:
        changed = False
        for n, outs in syn.items():
            if n in syn_reaches:
                continue
            if any(m in syn_reaches for m in outs):
                syn_reaches.add(n)
                changed = True

    # ── frames: a suspendable function in a cycle has no static bound
    unsized = {n for n in reaches
               if len(comp.get(n, frozenset([n]))) > 1
               or n in g.get(n, ())}

    return {
        "path": path, "errors": errs, "fns": set(c.fns),
        "coloured": coloured, "reaches": reaches,
        "syn_reaches": syn_reaches, "unsized": unsized,
        "bodyless": {n for n, f in c.fns.items() if f.body is None},
    }


def report(rs):
    w = 62
    print("\n" + "=" * w)
    print("CAN THE EFFECT ROW DRIVE COROUTINE LOWERING?")
    print("=" * w)
    unsound, tight_miss, syn_miss = set(), set(), set()
    allu = set()
    for r in rs:
        print(f"\n{r['path']}   ({len(r['fns'])} functions, "
              f"{len(r['errors'])} static errors)")
        if r["errors"]:
            for e in r["errors"][:3]:
                print("   ! " + e.split(": ", 1)[-1].split("\n")[0][:70])
        print(f"   row says may-suspend : {sorted(r['coloured']) or '-'}")
        print(f"   actually can suspend : {sorted(r['reaches']) or '-'}")
        u = r["reaches"] - r["coloured"]
        o = r["coloured"] - r["reaches"]
        s = r["reaches"] - r["syn_reaches"]
        unsound |= u
        tight_miss |= o
        syn_miss |= s
        allu |= r["unsized"]
        print(f"   H1 sound      : {'yes' if not u else 'NO — ' + str(sorted(u))}")
        print(f"   H2 tight      : {'yes' if not o else 'no — over-coloured: ' + str(sorted(o))}")
        print(f"   H4 syntactic  : {'yes' if not s else 'NO — only the runtime edge reaches ' + str(sorted(s))}")
        print(f"   H3 sized      : {'yes' if not r['unsized'] else 'NO — heap frame needed for ' + str(sorted(r['unsized']))}")
        if r["bodyless"]:
            print(f"   trusted       : {sorted(r['bodyless'])} (row believed, not checked)")

    print("\n" + "-" * w)
    print(f"H1 SOUND      {'HOLDS' if not unsound else 'FAILS: ' + str(sorted(unsound))}")
    print(f"H2 TIGHT      {'HOLDS' if not tight_miss else 'FAILS (cost): ' + str(sorted(tight_miss))}")
    print(f"H3 SIZED      {'HOLDS' if not allu else 'FAILS: ' + str(sorted(allu))}")
    print(f"H4 SYNTACTIC  {'HOLDS' if not syn_miss else 'FAILS: ' + str(sorted(syn_miss))}")
    print(f"H5 COMPOSABLE {h5()}")
    print("-" * w)


def h5():
    """Can a combinator over a function be written at all? The answer is
       in the grammar, so ask the parser rather than arguing."""
    for src in ["fn map(f: fn(u32) -> u32, xs: list<u32>) -> list<u32> { xs }",
                "fn retry(f: fn() -> bool, n: u32) -> bool { f() }",
                "fn apply(f: fn(u32) -> u32, x: u32) -> u32 { f(x) }"]:
        try:
            parse(src, "<h5>")
            return "HOLDS (a function type parses?!)"
        except ParseError:
            pass
    return ("FAILS: no arrow type, so `map`, `retry` and `with_timeout` "
            "cannot be written over a function at all")


if __name__ == "__main__":
    paths = sys.argv[1:] or [os.path.join(ROOT, "examples", "chan.hew")]
    report([analyse(p) for p in paths])
